-- Prove2me | solution 1 for DerivativeChainPrivate.almostRealThreePairs
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-29T09:42:57.675988+00:00
-- url     : https://prove2.me/submissions/d6bcc300-3ff2-4241-97ee-3855731f28d2

import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Definitions.hex_e1.hex_5d.Def_DerivativeChainContinuation_RowCovariance
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_ee.hex_00.Def_DerivativeChainAnalytic_FiniteBalancedHistoryLaw
import Definitions.hex_70.hex_fd.Def_DerivativeChainAnalytic_UniformWasserstein
import Theorems.hex_e7.hex_b0.Thm_DerivativeChainContinuation_schoenbergDeficit_nonneg
import Theorems.hex_08.hex_3d.Thm_DerivativeChainContinuation_uniform_polynomial_tower
import Theorems.hex_a5.hex_f0.Thm_DerivativeChainPhaseLock_uniform_transport_actual_history_law
import Theorems.hex_36.hex_d2.Thm_DerivativeChainPrivate_rb5_of_finite_prefix_budget
import Theorems.hex_79.hex_8e.Thm_DerivativeChainPrivate_rb5_thresholds
import Theorems.hex_42.hex_c5.Thm_DerivativeChainPrivate_almost_real_row_count
import Theorems.hex_3d.hex_ca.Thm_DerivativeChainPrivate_exists_chain_cost_le_sqrt

open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation
open DerivativeChainFiniteHistory DerivativeChainPhaseLock

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace AlmostRealRB5

/-! ### Part 1: Rolle Triangle Suffix (Real Polynomials) -/

private lemma count_map_univ_eq {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (x : β) :
    (Finset.univ.val.map f).count x = (Finset.univ.filter (fun i => f i = x)).card := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

/-- One-step Rolle interlacing on a sorted tuple of real roots (including multiplicities). -/
lemma rolle_step_sorted (q : Polynomial ℝ) (hq : q ≠ 0) (k : ℕ) (hk : 1 ≤ k)
    (xs : Fin (k + 1) → ℝ) (hmono : Monotone xs)
    (hsub : (Finset.univ.val.map xs) ≤ q.roots) :
    ∃ ys : Fin k → ℝ, Monotone ys ∧ (Finset.univ.val.map ys) ≤ q.derivative.roots ∧
      (∀ i : Fin k, xs i.castSucc ≤ ys i ∧ ys i ≤ xs i.succ) := by
  classical
  have hqd : q.derivative ≠ 0 := by
    intro hd
    have hcard := Multiset.card_le_card hsub
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hcard
    have hdeg : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
    have hdeg0 : q.natDegree = 0 := by
      rw [Polynomial.eq_C_of_derivative_eq_zero hd, Polynomial.natDegree_C]
    omega
  -- Choose ys i in [xs i, xs (i+1)]: if equal pick xs i, else pick Rolle root in (xs i, xs (i+1))
  have hex : ∀ i : Fin k, ∃ y : ℝ,
      q.derivative.IsRoot y ∧
      (xs i.castSucc = xs i.succ → y = xs i.castSucc) ∧
      (xs i.castSucc < xs i.succ → xs i.castSucc < y ∧ y < xs i.succ) := by
    intro i
    have hle : xs i.castSucc ≤ xs i.succ := hmono (Fin.castSucc_le_succ i)
    rcases eq_or_lt_of_le hle with heq | hlt
    · refine ⟨xs i.castSucc, ?_, fun _ => rfl, fun h => (lt_irrefl _ (heq ▸ h)).elim⟩
      -- xs i appears at least twice in Finset.univ.val.map xs ≤ q.roots
      have hcnt : 2 ≤ (Finset.univ.val.map xs).count (xs i.castSucc) := by
        rw [count_map_univ_eq]
        have hsub2 : ({i.castSucc, i.succ} : Finset (Fin (k + 1))) ⊆
            Finset.univ.filter (fun j => xs j = xs i.castSucc) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hj with rfl | rfl
          · rfl
          · exact heq.symm
        have h2 : ({i.castSucc, i.succ} : Finset (Fin (k + 1))).card = 2 :=
          Finset.card_pair Fin.castSucc_lt_succ.ne
        exact h2 ▸ Finset.card_le_card hsub2
      have hmult : 2 ≤ q.rootMultiplicity (xs i.castSucc) := by
        have h1 := Multiset.count_le_of_le (xs i.castSucc) hsub
        rw [Polynomial.count_roots] at h1
        omega
      have hdmult := Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity q (xs i.castSucc)
      have hpos : 0 < q.derivative.rootMultiplicity (xs i.castSucc) := by omega
      exact (Polynomial.rootMultiplicity_pos hqd).mp hpos
    · have hmem1 : xs i.castSucc ∈ q.roots :=
        Multiset.mem_of_le hsub (Multiset.mem_map_of_mem xs (Finset.mem_val.mpr (Finset.mem_univ _)))
      have hmem2 : xs i.succ ∈ q.roots :=
        Multiset.mem_of_le hsub (Multiset.mem_map_of_mem xs (Finset.mem_val.mpr (Finset.mem_univ _)))
      have hr1 : q.eval (xs i.castSucc) = 0 := Polynomial.isRoot_of_mem_roots hmem1
      have hr2 : q.eval (xs i.succ) = 0 := Polynomial.isRoot_of_mem_roots hmem2
      obtain ⟨y, hy, hdy⟩ := exists_deriv_eq_zero hlt q.continuousOn (hr1.trans hr2.symm)
      refine ⟨y, ?_, fun h => (hlt.ne h).elim, fun _ => hy⟩
      rwa [Polynomial.IsRoot, ← q.deriv]
  choose ys hys_root hys_eq hys_lt using hex
  have hbetween : ∀ i : Fin k, xs i.castSucc ≤ ys i ∧ ys i ≤ xs i.succ := by
    intro i
    rcases eq_or_lt_of_le (hmono (Fin.castSucc_le_succ i)) with heq | hlt
    · rw [hys_eq i heq]; exact ⟨le_rfl, heq.le⟩
    · exact ⟨(hys_lt i hlt).1.le, (hys_lt i hlt).2.le⟩
  have hys_mono : Monotone ys := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h1 : ys i ≤ xs i.succ := (hbetween i).2
      have h2 : xs i.succ ≤ xs j.castSucc := hmono (by exact Fin.succ_le_castSucc_iff.mpr hlt)
      have h3 : xs j.castSucc ≤ ys j := (hbetween j).1
      exact h1.trans (h2.trans h3)
  refine ⟨ys, hys_mono, ?_, hbetween⟩
  rw [Multiset.le_iff_count]
  intro x
  rw [Polynomial.count_roots]
  -- Count indices i : Fin k with ys i = x
  have hcnt_eq : (Finset.univ.val.map ys).count x = (Finset.univ.filter (fun i : Fin k => ys i = x)).card :=
    count_map_univ_eq ys x
  rw [hcnt_eq]
  set S := Finset.univ.filter (fun i : Fin k => ys i = x)
  by_cases hS : S.card = 0
  · rw [hS]; exact Nat.zero_le _
  by_cases hS1 : S.card = 1
  · rw [hS1]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hS1
    have hmem : i ∈ S := by rw [hi]; simp
    have hroot : q.derivative.IsRoot x := by
      have hyeq : ys i = x := (Finset.mem_filter.mp hmem).2
      rw [← hyeq]; exact hys_root i
    exact (Polynomial.rootMultiplicity_pos hqd).mpr hroot
  -- If S.card ≥ 2, then for EVERY i ∈ S, xs i.castSucc = x ∧ xs i.succ = x!
  -- Wait: actually if i < j are in S, then xs i.succ ≤ ys j = x = ys i ≤ xs i.succ,
  -- and even for a single i ∈ S, if xs i.castSucc < xs i.succ then x ∈ (xs i.castSucc, xs i.succ)
  -- which is disjoint from all other intervals [xs j.castSucc, xs j.succ], forcing S.card = 1!
  have hall_eq : ∀ i ∈ S, xs i.castSucc = x ∧ xs i.succ = x := by
    intro i hi
    have hyeq : ys i = x := (Finset.mem_filter.mp hi).2
    by_contra hne
    have hlt : xs i.castSucc < xs i.succ := by
      rcases eq_or_lt_of_le (hmono (Fin.castSucc_le_succ i)) with heq | hlt
      · exfalso; apply hne
        have := hys_eq i heq
        exact ⟨by linarith, by linarith⟩
      · exact hlt
    have hstrict := hys_lt i hlt
    rw [hyeq] at hstrict
    -- Then no other j ≠ i can have ys j = x!
    have hsub1 : S ⊆ {i} := by
      intro j hj
      rw [Finset.mem_singleton]
      by_contra hji
      have hjy : ys j = x := (Finset.mem_filter.mp hj).2
      rcases lt_or_gt_of_ne hji with hltj | hgtj
      · have h1 : ys j ≤ xs j.succ := (hbetween j).2
        have h2 : xs j.succ ≤ xs i.castSucc := hmono (Fin.succ_le_castSucc_iff.mpr hltj)
        linarith
      · have h1 : xs i.succ ≤ xs j.castSucc := hmono (Fin.succ_le_castSucc_iff.mpr hgtj)
        have h2 : xs j.castSucc ≤ ys j := (hbetween j).1
        linarith
    have hle1 : S.card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
    omega
  -- Now S.card + 1 ≤ (Finset.univ.filter (fun j : Fin (k+1) => xs j = x)).card!
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let T := Finset.univ.filter (fun j : Fin (k + 1) => xs j = x)
  have himg : S.image Fin.castSucc ⊆ T := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hall_eq i hi).1⟩
  -- Also the maximum element imax of S has imax.succ ∈ T \ (S.image Fin.castSucc)!
  let imax := S.max' ⟨i0, hi0⟩
  have himax_mem : imax ∈ S := Finset.max'_mem S ⟨i0, hi0⟩
  have hsucc_in : imax.succ ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hall_eq imax himax_mem).2⟩
  have hsucc_not : imax.succ ∉ S.image Fin.castSucc := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
    have hle : j ≤ imax := Finset.le_max' S j hj
    have hval : j.val = imax.val + 1 := by
      have := congrArg Fin.val hjeq
      simpa using this
    have hval_le : j.val ≤ imax.val := hle
    omega
  have hcard_T : S.card + 1 ≤ T.card := by
    have hsub' : insert imax.succ (S.image Fin.castSucc) ⊆ T :=
      Finset.insert_subset hsucc_in himg
    have hc1 := Finset.card_le_card hsub'
    rw [Finset.card_insert_of_notMem hsucc_not, Finset.card_image_of_injective _ (Fin.castSucc_injective k)] at hc1
    exact hc1
  have hcnt_xs : T.card ≤ q.rootMultiplicity x := by
    have h1 := Multiset.count_le_of_le x hsub
    rw [Polynomial.count_roots] at h1
    have h2 : (Finset.univ.val.map xs).count x = T.card := count_map_univ_eq xs x
    omega
  have hdmult := Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity q x
  omega

/-- Iterated Rolle triangle: from `k + 1` real roots of `q` in `[-1, 1]`, we obtain a real root `a₀`
of `derivative^[k] q` in `[-1, 1]` and an actual real suffix `suf : Fin (k + 1) → ℝ` through
`derivative^[k] q, ..., derivative^[0] q` of cost `≤ 1 - |a₀|`. -/
lemma rolle_triangle_suffix (k : ℕ) (q : Polynomial ℝ) (hq : q ≠ 0)
    (hcard : k + 1 ≤ q.roots.card) (hbound : ∀ x ∈ q.roots, |x| ≤ 1) :
    ∃ (a₀ : ℝ) (suf : Fin (k + 1) → ℝ),
      |a₀| ≤ 1 ∧ suf 0 = a₀ ∧
      (∀ i : Fin (k + 1), (Polynomial.derivative^[k - i.val] q).IsRoot (suf i)) ∧
      (∑ i : Fin k, |suf ⟨i.val + 1, by omega⟩ - suf ⟨i.val, by omega⟩|) ≤ 1 - |a₀| := by
  -- First extract a sorted tuple xs : Fin (k + 1) → ℝ with xs ≤ q.roots
  have hex_xs : ∃ xs : Fin (k + 1) → ℝ, Monotone xs ∧ (Finset.univ.val.map xs) ≤ q.roots := by
    let L := q.roots.sort (· ≤ ·)
    have hL_len : k + 1 ≤ L.length := by
      rw [Multiset.length_sort]; exact hcard
    have hL_sorted : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort q.roots (· ≤ ·)
    let xs : Fin (k + 1) → ℝ := fun i => L.get ⟨i.val, by omega⟩
    refine ⟨xs, ?_, ?_⟩
    · intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_get.mp hL_sorted ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hlt
    · have htake : (L.take (k + 1) : Multiset ℝ) ≤ q.roots := by
        have hsub : (L.take (k + 1)).Sublist L := List.take_sublist _ _
        have hle : (L.take (k + 1) : Multiset ℝ) ≤ (L : Multiset ℝ) :=
          Multiset.coe_le.mpr hsub.subperm
        rwa [Multiset.sort_eq] at hle
      have heq : Finset.univ.val.map xs = (L.take (k + 1) : Multiset ℝ) := by
        have hlist : (List.finRange (k + 1)).map xs = L.take (k + 1) := by
          apply List.ext_getElem
          · simp [List.length_take, Nat.min_eq_left hL_len]
          · intro i h1 h2
            simp [xs, List.get_eq_getElem]
        have hfin : (Finset.univ : Finset (Fin (k + 1))).val = (List.finRange (k + 1) : Multiset (Fin (k + 1))) :=
          rfl
        rw [hfin, Multiset.map_coe, hlist]
      rwa [heq]
  obtain ⟨xs, hxs_mono, hxs_sub⟩ := hex_xs
  -- Induct on k to build BOTH left-monotone and right-monotone suffixes from the apex a₀!
  have hboth : ∀ (m : ℕ) (p : Polynomial ℝ), p ≠ 0 →
      ∀ (ys : Fin (m + 1) → ℝ), Monotone ys → (Finset.univ.val.map ys) ≤ p.roots →
      ∃ (a₀ : ℝ) (sL sR : Fin (m + 1) → ℝ),
        sL 0 = a₀ ∧ sR 0 = a₀ ∧
        sL (Fin.last m) = ys 0 ∧ sR (Fin.last m) = ys (Fin.last m) ∧
        (∀ i : Fin (m + 1), (Polynomial.derivative^[m - i.val] p).IsRoot (sL i)) ∧
        (∀ i : Fin (m + 1), (Polynomial.derivative^[m - i.val] p).IsRoot (sR i)) ∧
        Antitone sL ∧ Monotone sR := by
    intro m
    induction m with
    | zero =>
      intro p _ ys _ hsub
      refine ⟨ys 0, ys, ys, rfl, rfl, rfl, rfl, ?_, ?_, fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j],
        fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]⟩
      · intro i; rw [Fin.eq_zero i]; simp
        exact Polynomial.isRoot_of_mem_roots (Multiset.mem_of_le hsub (Multiset.mem_map_of_mem ys (Finset.mem_val.mpr (Finset.mem_univ _))))
      · intro i; rw [Fin.eq_zero i]; simp
        exact Polynomial.isRoot_of_mem_roots (Multiset.mem_of_le hsub (Multiset.mem_map_of_mem ys (Finset.mem_val.mpr (Finset.mem_univ _))))
    | succ m ih =>
      intro p hp ys hmono hsub
      obtain ⟨zs, hzs_mono, hzs_sub, hbet⟩ := rolle_step_sorted p hp (m + 1) (by omega) ys hmono hsub
      have hpd : p.derivative ≠ 0 := by
        intro hd
        have h1 := Multiset.card_le_card hzs_sub
        rw [hd, Polynomial.roots_zero] at h1
        simp at h1
      obtain ⟨a₀, sL', sR', hL0, hR0, hLend, hRend, hLroot, hRroot, hLanti, hRmono⟩ :=
        ih p.derivative hpd zs hzs_mono hzs_sub
      let sL : Fin (m + 2) → ℝ := Fin.snoc sL' (ys 0)
      let sR : Fin (m + 2) → ℝ := Fin.snoc sR' (ys (Fin.last (m + 1)))
      have hys0_root : p.IsRoot (ys 0) :=
        Polynomial.isRoot_of_mem_roots (Multiset.mem_of_le hsub (Multiset.mem_map_of_mem ys (Finset.mem_val.mpr (Finset.mem_univ _))))
      have hyslast_root : p.IsRoot (ys (Fin.last (m + 1))) :=
        Polynomial.isRoot_of_mem_roots (Multiset.mem_of_le hsub (Multiset.mem_map_of_mem ys (Finset.mem_val.mpr (Finset.mem_univ _))))
      refine ⟨a₀, sL, sR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [sL] using hL0
      · simpa [sR] using hR0
      · simp [sL]
      · simp [sR]
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [sL]; exact hys0_root
        · intro j
          have heq : m + 1 - j.castSucc.val = (m - j.val) + 1 := by
            simp only [Fin.val_castSucc]; omega
          rw [heq, Function.iterate_succ_apply]
          simpa [sL] using hLroot j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [sR]; exact hyslast_root
        · intro j
          have heq : m + 1 - j.castSucc.val = (m - j.val) + 1 := by
            simp only [Fin.val_castSucc]; omega
          rw [heq, Function.iterate_succ_apply]
          simpa [sR] using hRroot j
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => le_rfl) (fun j' h => ?_) j
          exfalso; have := j'.isLt; exact absurd h (by simp [Fin.le_iff_val_le_val]; omega)
        · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
          · simp only [sL, Fin.snoc_castSucc, Fin.snoc_last]
            have h1 : ys 0 ≤ zs 0 := (hbet 0).1
            have h2 : zs 0 = sL' (Fin.last m) := hLend.symm
            have h3 : sL' (Fin.last m) ≤ sL' i' := hLanti (Fin.le_last i')
            exact h1.trans (h2 ▸ h3)
          · simp only [sL, Fin.snoc_castSucc]
            exact hLanti (Fin.castSucc_le_castSucc_iff.mp h)
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => le_rfl) (fun j' h => ?_) j
          exfalso; have := j'.isLt; exact absurd h (by simp [Fin.le_iff_val_le_val]; omega)
        · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
          · simp only [sR, Fin.snoc_castSucc, Fin.snoc_last]
            have h1 : sR' i' ≤ sR' (Fin.last m) := hRmono (Fin.le_last i')
            have h2 : sR' (Fin.last m) = zs (Fin.last m) := hRend
            have h3 : zs (Fin.last m) ≤ ys (Fin.last (m + 1)) := (hbet (Fin.last m)).2
            exact h1.trans (h2 ▸ h3)
          · simp only [sR, Fin.snoc_castSucc]
            exact hRmono (Fin.castSucc_le_castSucc_iff.mp h)
  obtain ⟨a₀, sL, sR, hL0, hR0, hLend, hRend, hLroot, hRroot, hLanti, hRmono⟩ :=
    hboth k q hq xs hxs_mono hxs_sub
  have hxs0_b : |xs 0| ≤ 1 :=
    hbound (xs 0) (Multiset.mem_of_le hxs_sub (Multiset.mem_map_of_mem xs (Finset.mem_val.mpr (Finset.mem_univ _))))
  have hxslast_b : |xs (Fin.last k)| ≤ 1 :=
    hbound (xs (Fin.last k)) (Multiset.mem_of_le hxs_sub (Multiset.mem_map_of_mem xs (Finset.mem_val.mpr (Finset.mem_univ _))))
  have ha0_lo : xs 0 ≤ a₀ := by
    rw [← hL0, ← hLend]; exact hLanti (Fin.zero_le _)
  have ha0_hi : a₀ ≤ xs (Fin.last k) := by
    rw [← hR0, ← hRend]; exact hRmono (Fin.zero_le _)
  have ha0_b : |a₀| ≤ 1 := by
    rw [abs_le] at hxs0_b hxslast_b ⊢
    exact ⟨by linarith, by linarith⟩
  -- Telescoping costs for sL (antitone) and sR (monotone)
  have hcostL : ∑ i : Fin k, |sL ⟨i.val + 1, by omega⟩ - sL ⟨i.val, by omega⟩| = a₀ - xs 0 := by
    have hstep : ∀ i : Fin k, |sL ⟨i.val + 1, by omega⟩ - sL ⟨i.val, by omega⟩| =
        sL ⟨i.val, by omega⟩ - sL ⟨i.val + 1, by omega⟩ := by
      intro i
      have hle : sL ⟨i.val + 1, by omega⟩ ≤ sL ⟨i.val, by omega⟩ :=
        hLanti (show (⟨i.val, by omega⟩ : Fin (k + 1)) ≤ ⟨i.val + 1, by omega⟩ by exact Nat.le_succ _)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    simp_rw [hstep]
    let g : ℕ → ℝ := fun j => if h : j < k + 1 then sL ⟨j, h⟩ else 0
    have hfin : ∑ i : Fin k, (sL ⟨i.val, by omega⟩ - sL ⟨i.val + 1, by omega⟩) =
        -(∑ i ∈ Finset.range k, (g (i + 1) - g i)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => g (i + 1) - g i), ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp [g, show i.val + 1 < k + 1 by omega, show i.val < k + 1 by omega]
    rw [hfin, Finset.sum_range_sub g k]
    simp only [g, lt_add_iff_pos_right, Nat.lt_one_iff, zero_lt_one, ↓reduceDIte, Nat.zero_lt_succ]
    have h0 : sL ⟨0, Nat.zero_lt_succ k⟩ = a₀ := hL0
    have hk' : sL ⟨k, Nat.lt_succ_self k⟩ = xs 0 := hLend
    linarith
  have hcostR : ∑ i : Fin k, |sR ⟨i.val + 1, by omega⟩ - sR ⟨i.val, by omega⟩| = xs (Fin.last k) - a₀ := by
    have hstep : ∀ i : Fin k, |sR ⟨i.val + 1, by omega⟩ - sR ⟨i.val, by omega⟩| =
        sR ⟨i.val + 1, by omega⟩ - sR ⟨i.val, by omega⟩ := by
      intro i
      have hle : sR ⟨i.val, by omega⟩ ≤ sR ⟨i.val + 1, by omega⟩ :=
        hRmono (show (⟨i.val, by omega⟩ : Fin (k + 1)) ≤ ⟨i.val + 1, by omega⟩ by exact Nat.le_succ _)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    simp_rw [hstep]
    let g : ℕ → ℝ := fun j => if h : j < k + 1 then sR ⟨j, h⟩ else 0
    have hfin : ∑ i : Fin k, (sR ⟨i.val + 1, by omega⟩ - sR ⟨i.val, by omega⟩) =
        ∑ i ∈ Finset.range k, (g (i + 1) - g i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => g (i + 1) - g i)]
      apply Finset.sum_congr rfl; intro i _
      simp [g, show i.val + 1 < k + 1 by omega, show i.val < k + 1 by omega]
    rw [hfin, Finset.sum_range_sub g k]
    simp only [g, lt_add_iff_pos_right, Nat.lt_one_iff, zero_lt_one, ↓reduceDIte, Nat.zero_lt_succ]
    have h0 : sR ⟨0, Nat.zero_lt_succ k⟩ = a₀ := hR0
    have hk' : sR ⟨k, Nat.lt_succ_self k⟩ = xs (Fin.last k) := hRend
    linarith
  rcases le_total 0 a₀ with ha0_nn | ha0_np
  · refine ⟨a₀, sR, ha0_b, hR0, hRroot, ?_⟩
    rw [hcostR, abs_of_nonneg ha0_nn]
    linarith [(abs_le.mp hxslast_b).2]
  · refine ⟨a₀, sL, ha0_b, hL0, hLroot, ?_⟩
    rw [hcostL, abs_of_nonpos ha0_np]
    linarith [(abs_le.mp hxs0_b).1]


/-! ### Part 2: Uniform-Root Martingale Prefix + Schoenberg Variance Contraction -/

lemma complexRowProduct_row_eq {n : ℕ} (a : Fin n → ℂ) (hn : 1 ≤ n)
    (r : ComplexRootRows) (htop : r (n - 1) = a ∘ Fin.cast (by omega))
    (hstep : ∀ k < n - 1, UniformPolynomialStep r k) :
    ∀ k ≤ n - 1, ∃ C0 : ℂ, C0 ≠ 0 ∧ row a (k + 1) = C C0 * complexRowProduct r k := by
  intro k hk
  -- Induct downward from k = n - 1
  have hdown : ∀ d ≤ n - 1, ∃ C0 : ℂ, C0 ≠ 0 ∧
      row a (n - d) = C C0 * complexRowProduct r (n - 1 - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨1, one_ne_zero, ?_⟩
      simp only [Nat.sub_zero, map_one, one_mul, row, Nat.sub_self, Function.iterate_zero_apply,
        fromRoots, complexRowProduct, htop]
      exact (Fintype.prod_equiv (finCongr (by omega : n - 1 + 1 = n))
        (fun i : Fin (n - 1 + 1) => X - C (a (Fin.cast (by omega) i)))
        (fun i : Fin n => X - C (a i)) (fun i => rfl)).symm
    | succ d ih =>
      intro hd
      obtain ⟨C0, hC0, hprev⟩ := ih (by omega)
      have hrow_step : row a (n - (d + 1)) = (row a (n - d)).derivative := by
        simp only [row]
        have heq : n - (n - (d + 1)) = (n - (n - d)) + 1 := by omega
        rw [heq, Function.iterate_succ_apply']
      have hk_lt : n - 1 - (d + 1) < n - 1 := by omega
      have hder := (hstep (n - 1 - (d + 1)) hk_lt).1
      have hidx : n - 1 - (d + 1) + 1 = n - 1 - d := by omega
      rw [hidx] at hder
      rw [hrow_step, hprev, Polynomial.derivative_C_mul, hder]
      refine ⟨C0 * ((n - 1 - (d + 1) + 2 : ℕ) : ℂ), ?_, ?_⟩
      · apply mul_ne_zero hC0
        exact_mod_cast (show n - 1 - (d + 1) + 2 ≠ 0 by omega)
      · have hc2 : ((n - 1 - (d + 1) + 2 : ℕ) : ℂ) = ((n - 1 - (d + 1) : ℕ) : ℂ) + 2 := by
          push_cast; ring
        rw [hc2, map_mul, mul_assoc]
  obtain ⟨C0, hC0, h⟩ := hdown (n - 1 - k) (by omega)
  have h1 : n - (n - 1 - k) = k + 1 := by omega
  have h2 : n - 1 - (n - 1 - k) = k := by omega
  rw [h1, h2] at h
  exact ⟨C0, hC0, h⟩

lemma uniform_tower_centroid (r : ComplexRootRows) (m : ℕ)
    (hstep : ∀ k < m, UniformPolynomialStep r k) :
    ∀ k ≤ m, ∑ j : Fin (k + 1), ((k + 1 : ℝ)⁻¹ : ℂ) * r k j = r 0 0 := by
  intro k
  induction k with
  | zero =>
    intro _; simp
  | succ k ih =>
    intro hk
    obtain ⟨_, K, _, _, hmean, hmarg⟩ := hstep k (by omega)
    have hprev := ih (by omega)
    rw [← hprev]
    have h1 : ∑ j : Fin (k + 1), ((k + 1 : ℝ)⁻¹ : ℂ) * r k j =
        ∑ j : Fin (k + 1), ∑ i : Fin (k + 2),
          ((k + 1 : ℝ)⁻¹ : ℂ) * (K j i : ℂ) * r (k + 1) i := by
      apply Finset.sum_congr rfl; intro j _
      rw [← hmean j, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_mul]
    congr 1
    have hm := congrArg (fun x : ℝ => (x : ℂ)) (hmarg i)
    push_cast at hm ⊢
    have h11 : ((k : ℂ) + 1 + 1) = (k : ℂ) + 2 := by ring
    rw [h11]
    exact hm.symm

lemma uniform_step_orthogonality {k : ℕ} (x : Fin (k + 1) → ℂ) (y : Fin (k + 2) → ℂ)
    (K : Fin (k + 1) → Fin (k + 2) → ℝ) (u : ℂ)
    (hK_nn : ∀ j i, 0 ≤ K j i) (hK_sum : ∀ j, ∑ i, K j i = 1)
    (hK_mean : ∀ j, ∑ i, (K j i : ℂ) * y i = x j)
    (hK_marg : ∀ i, ∑ j, (k + 1 : ℝ)⁻¹ * K j i = (k + 2 : ℝ)⁻¹) :
    ∑ j : Fin (k + 1), (k + 1 : ℝ)⁻¹ * (∑ i : Fin (k + 2), K j i * ‖y i - x j‖ ^ 2) =
      ((k + 2 : ℝ)⁻¹ * ∑ i : Fin (k + 2), ‖y i - u‖ ^ 2) -
      ((k + 1 : ℝ)⁻¹ * ∑ j : Fin (k + 1), ‖x j - u‖ ^ 2) := by
  have hpoint : ∀ j : Fin (k + 1),
      ∑ i : Fin (k + 2), K j i * ‖y i - u‖ ^ 2 =
        ‖x j - u‖ ^ 2 + ∑ i : Fin (k + 2), K j i * ‖y i - x j‖ ^ 2 := by
    intro j
    have hexp : ∀ i : Fin (k + 2),
        ‖y i - u‖ ^ 2 = ‖y i - x j‖ ^ 2 + ‖x j - u‖ ^ 2 +
          2 * ((y i - x j) * starRingEnd ℂ (x j - u)).re := by
      intro i
      have hsplit : y i - u = (y i - x j) + (x j - u) := by ring
      rw [hsplit, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
    simp_rw [hexp, mul_add, Finset.sum_add_distrib]
    have hconst : ∑ i : Fin (k + 2), K j i * ‖x j - u‖ ^ 2 = ‖x j - u‖ ^ 2 := by
      rw [← Finset.sum_mul, hK_sum j, one_mul]
    have hcross : ∑ i : Fin (k + 2), K j i * (2 * ((y i - x j) * starRingEnd ℂ (x j - u)).re) = 0 := by
      have h1 : ∑ i : Fin (k + 2), K j i * (2 * ((y i - x j) * starRingEnd ℂ (x j - u)).re) =
          2 * (((∑ i : Fin (k + 2), (K j i : ℂ) * (y i - x j)) * starRingEnd ℂ (x j - u)).re) := by
        rw [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        have : ((K j i : ℂ) * (y i - x j) * starRingEnd ℂ (x j - u)).re =
            K j i * ((y i - x j) * starRingEnd ℂ (x j - u)).re := by
          rw [mul_assoc, Complex.re_ofReal_mul]
        rw [this]; ring
      rw [h1]
      have hzero : ∑ i : Fin (k + 2), (K j i : ℂ) * (y i - x j) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hK_mean j, ← Finset.sum_mul]
        have hs : (∑ i : Fin (k + 2), (K j i : ℂ)) = 1 := by
          exact_mod_cast hK_sum j
        rw [hs, one_mul, sub_self]
      rw [hzero, zero_mul, Complex.zero_re, mul_zero]
    linarith
  have havg :
      ∑ j : Fin (k + 1), (k + 1 : ℝ)⁻¹ * (∑ i : Fin (k + 2), K j i * ‖y i - u‖ ^ 2) =
      (k + 2 : ℝ)⁻¹ * ∑ i : Fin (k + 2), ‖y i - u‖ ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    have h1 : ∑ j : Fin (k + 1), (k + 1 : ℝ)⁻¹ * (K j i * ‖y i - u‖ ^ 2) =
        (∑ j : Fin (k + 1), (k + 1 : ℝ)⁻¹ * K j i) * ‖y i - u‖ ^ 2 := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
    rw [h1, hK_marg i]
  have hsum :
      ∑ j : Fin (k + 1), (k + 1 : ℝ)⁻¹ * (∑ i : Fin (k + 2), K j i * ‖y i - u‖ ^ 2) =
      ((k + 1 : ℝ)⁻¹ * ∑ j : Fin (k + 1), ‖x j - u‖ ^ 2) +
      ∑ j : Fin (k + 1), (k + 1 : ℝ)⁻¹ * (∑ i : Fin (k + 2), K j i * ‖y i - x j‖ ^ 2) := by
    simp_rw [hpoint, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

lemma uniformKernelCost_le_sqrt_var_diff {k : ℕ} (x : Fin (k + 1) → ℂ) (y : Fin (k + 2) → ℂ)
    (K : Fin (k + 1) → Fin (k + 2) → ℝ) (u : ℂ)
    (hK_nn : ∀ j i, 0 ≤ K j i) (hK_sum : ∀ j, ∑ i, K j i = 1)
    (hK_mean : ∀ j, ∑ i, (K j i : ℂ) * y i = x j)
    (hK_marg : ∀ i, ∑ j, (k + 1 : ℝ)⁻¹ * K j i = (k + 2 : ℝ)⁻¹) :
    uniformKernelCost x y K ≤
      Real.sqrt (((k + 2 : ℝ)⁻¹ * ∑ i : Fin (k + 2), ‖y i - u‖ ^ 2) -
                 ((k + 1 : ℝ)⁻¹ * ∑ j : Fin (k + 1), ‖x j - u‖ ^ 2)) := by
  have horth := uniform_step_orthogonality x y K u hK_nn hK_sum hK_mean hK_marg
  rw [← horth]
  apply Real.le_sqrt_of_sq_le
  -- Cauchy-Schwarz on Fin (k+1) × Fin (k+2)
  let p : Fin (k + 1) × Fin (k + 2) → ℝ := fun ji => (k + 1 : ℝ)⁻¹ * K ji.1 ji.2
  let f : Fin (k + 1) × Fin (k + 2) → ℝ := fun ji => Real.sqrt (p ji)
  let g : Fin (k + 1) × Fin (k + 2) → ℝ := fun ji => Real.sqrt (p ji) * ‖y ji.2 - x ji.1‖
  have hp_nn : ∀ ji, 0 ≤ p ji := fun ji => mul_nonneg (by positivity) (hK_nn ji.1 ji.2)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hsum_fg : ∑ ji : Fin (k + 1) × Fin (k + 2), f ji * g ji = uniformKernelCost x y K := by
    rw [Fintype.sum_prod_type]
    dsimp [uniformKernelCost]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    dsimp [f, g, p]
    have hsq : Real.sqrt ((k + 1 : ℝ)⁻¹ * K j i) * Real.sqrt ((k + 1 : ℝ)⁻¹ * K j i) =
        (k + 1 : ℝ)⁻¹ * K j i := Real.mul_self_sqrt (hp_nn (j, i))
    calc
      Real.sqrt ((k + 1 : ℝ)⁻¹ * K j i) * (Real.sqrt ((k + 1 : ℝ)⁻¹ * K j i) * ‖y i - x j‖)
          = (Real.sqrt ((k + 1 : ℝ)⁻¹ * K j i) * Real.sqrt ((k + 1 : ℝ)⁻¹ * K j i)) * ‖y i - x j‖ := by ring
      _ = (k + 1 : ℝ)⁻¹ * K j i * ‖y i - x j‖ := by rw [hsq]
      _ = (k + 1 : ℝ)⁻¹ * (K j i * ‖y i - x j‖) := by ring
  have hsum_f2 : ∑ ji : Fin (k + 1) × Fin (k + 2), (f ji) ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ j : Fin (k + 1), ∑ i : Fin (k + 2), (f (j, i)) ^ 2 = (k + 1 : ℝ)⁻¹ := by
      intro j
      have hsq : ∀ i : Fin (k + 2), (f (j, i)) ^ 2 = (k + 1 : ℝ)⁻¹ * K j i := fun i =>
        Real.sq_sqrt (hp_nn (j, i))
      simp_rw [hsq, ← Finset.mul_sum, hK_sum j, mul_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (k + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hsum_g2 : ∑ ji : Fin (k + 1) × Fin (k + 2), (g ji) ^ 2 =
      ∑ j : Fin (k + 1), (k + 1 : ℝ)⁻¹ * (∑ i : Fin (k + 2), K j i * ‖y i - x j‖ ^ 2) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    dsimp [g, p]
    rw [mul_pow, Real.sq_sqrt (hp_nn (j, i))]
    ring
  rw [hsum_fg, hsum_f2, one_mul, hsum_g2] at hcs
  exact hcs

private lemma roots_prod_X_sub_C_univ {n : ℕ} (f : Fin n → ℂ) :
    (∏ i : Fin n, (X - C (f i))).roots = Finset.univ.val.map f := by
  have h : (∏ i : Fin n, (X - C (f i))) =
      ((Finset.univ.val.map f).map (fun z => X - C z)).prod := by
    rw [Multiset.map_map]; rfl
  rw [h, Polynomial.roots_multiset_prod_X_sub_C]

private lemma natDegree_prod_X_sub_C_univ {n : ℕ} (f : Fin n → ℂ) :
    (∏ i : Fin n, (X - C (f i))).natDegree = n := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (f i))]
  simp

lemma row_variance_contraction (r : ComplexRootRows) (m : ℕ)
    (hstep : ∀ k < m, UniformPolynomialStep r k) :
    let u := r 0 0
    let V : ℕ → ℝ := fun k => (k + 1 : ℝ)⁻¹ * ∑ j : Fin (k + 1), ‖r k j - u‖ ^ 2
    ∀ k ≤ m, (m : ℝ) * V k ≤ (k : ℝ) * V m := by
  intro u V
  -- First prove one-step Schoenberg inequality: (k + 1) * V k ≤ k * V (k + 1) for k < m
  have h1step : ∀ k < m, ((k + 1 : ℝ)) * V k ≤ (k : ℝ) * V (k + 1) := by
    intro k hk
    -- Centered polynomial p_k = ∏ i, (X - C (r (k+1) i - u))
    let p : Polynomial ℂ := ∏ i : Fin (k + 2), (X - C (r (k + 1) i - u))
    let q : Polynomial ℂ := ∏ j : Fin (k + 1), (X - C (r k j - u))
    have hp_monic : p.Monic := Polynomial.monic_prod_X_sub_C (fun i => r (k + 1) i - u) Finset.univ
    have hp_deg : p.natDegree = k + 2 := natDegree_prod_X_sub_C_univ (fun i => r (k + 1) i - u)
    have hp_roots : p.roots = Finset.univ.val.map (fun i : Fin (k + 2) => r (k + 1) i - u) :=
      roots_prod_X_sub_C_univ (fun i => r (k + 1) i - u)
    have hq_roots : q.roots = Finset.univ.val.map (fun j : Fin (k + 1) => r k j - u) :=
      roots_prod_X_sub_C_univ (fun j => r k j - u)
    have hp_center : p.roots.sum = 0 := by
      rw [hp_roots]
      change ∑ i : Fin (k + 2), (r (k + 1) i - u) = 0
      have hcent := uniform_tower_centroid r m hstep (k + 1) (by omega)
      have hk2 : ((k + 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
      have hsum : ∑ i : Fin (k + 2), r (k + 1) i = ((k + 2 : ℝ) : ℂ) * u := by
        have h1 := congrArg (fun z : ℂ => ((k + 2 : ℝ) : ℂ) * z) hcent
        rw [Finset.mul_sum] at h1
        have h2 : ∑ i : Fin (k + 2), ((k + 2 : ℝ) : ℂ) * ((((k + 1 : ℕ) + 1 : ℝ)⁻¹ : ℂ) * r (k + 1) i) =
            ∑ i : Fin (k + 2), r (k + 1) i := by
          apply Finset.sum_congr rfl; intro i _
          have hne : ((k : ℂ) + 1 + 1) ≠ 0 := by
            have : ((k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
            convert this using 1; push_cast; ring
          push_cast
          field_simp [hne]
          ring
        rw [h2] at h1
        exact h1
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsum]
      push_cast; ring
    have hmd : monicDerivative p = q := by
      have hp_comp : p = (complexRowProduct r (k + 1)).comp (X + C u) := by
        dsimp [p, complexRowProduct]
        rw [Polynomial.prod_comp]
        apply Finset.prod_congr rfl; intro i _
        simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
        ring
      have hq_comp : q = (complexRowProduct r k).comp (X + C u) := by
        dsimp [q, complexRowProduct]
        rw [Polynomial.prod_comp]
        apply Finset.prod_congr rfl; intro j _
        simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
        ring
      dsimp [monicDerivative]
      rw [hp_deg, hp_comp, Polynomial.derivative_comp]
      simp only [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
        add_zero, mul_one]
      rw [(hstep k hk).1, Polynomial.mul_comp, Polynomial.C_comp, ← hq_comp, one_mul, ← mul_assoc, ← map_mul]
      have hk2 : (k + 2 : ℂ) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
      push_cast
      rw [inv_mul_cancel₀ hk2, map_one, one_mul]
    have hdef := schoenbergDeficit_nonneg p hp_monic (by omega) hp_center
    dsimp [schoenbergDeficit, rootVariance] at hdef
    rw [hp_deg, hmd, hp_roots, hq_roots] at hdef
    have hq_deg : q.natDegree = k + 1 := natDegree_prod_X_sub_C_univ (fun j => r k j - u)
    rw [hq_deg] at hdef
    have hVp : ((Finset.univ.val.map (fun i : Fin (k + 2) => r (k + 1) i - u)).map Complex.normSq).sum /
        ((k + 2 : ℕ) : ℝ) = V (k + 1) := by
      rw [Multiset.map_map]
      change (∑ i : Fin (k + 2), Complex.normSq (r (k + 1) i - u)) / ((k + 2 : ℕ) : ℝ) = _
      dsimp [V]
      simp_rw [Complex.normSq_eq_norm_sq]
      push_cast; ring
    have hVq : ((Finset.univ.val.map (fun j : Fin (k + 1) => r k j - u)).map Complex.normSq).sum /
        ((k + 1 : ℕ) : ℝ) = V k := by
      rw [Multiset.map_map]
      change (∑ j : Fin (k + 1), Complex.normSq (r k j - u)) / ((k + 1 : ℕ) : ℝ) = _
      dsimp [V]
      simp_rw [Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hVp, hVq] at hdef
    have hk_sub2 : ((k + 2 - 2 : ℕ) : ℝ) = (k : ℝ) := by simp
    have hk_sub1 : ((k + 2 - 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hk_sub2, hk_sub1] at hdef
    linarith
  -- Induct on m - k? Even simpler: prove ∀ j ≤ m, (j : ℝ) * V k ≤ (k : ℝ) * V j by induction on j ≥ k!
  intro k hk
  have hgrow : ∀ j, k ≤ j → j ≤ m → (j : ℝ) * V k ≤ (k : ℝ) * V j := by
    intro j hkj
    induction j, hkj using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ t ht ih =>
      intro htm
      have hprev := ih (by omega)
      have hst := h1step t (by omega)
      by_cases ht0 : t = 0
      · subst ht0
        have hk0 : k = 0 := by omega
        subst hk0
        have hV0 : V 0 = 0 := by dsimp [V]; simp [u]
        rw [hV0]; simp
      · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
        have h1 : (t : ℝ) * ((t + 1 : ℝ) * V k) ≤ (t : ℝ) * ((k : ℝ) * V (t + 1)) := by
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          calc
            (t : ℝ) * ((t + 1 : ℝ) * V k) = ((t : ℝ) + 1) * ((t : ℝ) * V k) := by ring
            _ ≤ ((t : ℝ) + 1) * ((k : ℝ) * V t) := by nlinarith
            _ = (k : ℝ) * (((t : ℝ) + 1) * V t) := by ring
            _ ≤ (k : ℝ) * ((t : ℝ) * V (t + 1)) := by nlinarith
            _ = (t : ℝ) * ((k : ℝ) * V (t + 1)) := by ring
        push_cast
        nlinarith
  exact hgrow m hk le_rfl

/-- Master RB5 theorem: for any real-coefficient unit-disk polynomial of degree `n` with
`nonrealCount a ≤ c`, `1 ≤ c`, and `c + 2 ≤ n`, there is a complete chain of length
`≤ 1 + √(1 + c^2 / (n - 1 - c))`. -/
theorem almostReal_rb5_master {n : ℕ} (a : Fin n → ℂ)
    (hn : 1 ≤ n) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hr : RealCoefficients a) (c : ℕ) (hc : nonrealCount a ≤ c)
    (h1c : 1 ≤ c) (hnc : c + 2 ≤ n) :
    ∃ z : Fin n → ℂ, IsChain a z ∧
      chainCost z ≤ 1 + Real.sqrt (1 + (c : ℝ) ^ 2 / (((n : ℝ) - 1) - (c : ℝ))) := by
  -- 1. Build real polynomial and Rolle triangle suffix from row (c + 1) to row n
  obtain ⟨p, hp_map, hrows⟩ := almost_real_row_count a hr
  have hp_deg : p.natDegree = n := by
    simpa only [Nat.sub_self, Function.iterate_zero_apply] using (hrows n le_rfl).2.1
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  have hp_card : (n - (c + 1)) + 1 ≤ p.roots.card := by
    have h1 := (hrows n le_rfl).2.2
    simp only [Nat.sub_self, Function.iterate_zero_apply] at h1
    omega
  have hp_bound : ∀ x ∈ p.roots, |x| ≤ 1 := by
    intro x hx
    have hxr : (fromRoots a).eval (x : ℂ) = 0 := by
      rw [← hp_map]
      exact (Polynomial.isRoot_of_mem_roots hx).map (f := Complex.ofRealHom)
    rw [fromRoots, Polynomial.eval_prod] at hxr
    rcases Finset.prod_eq_zero_iff.mp hxr with ⟨i, _, hi⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    have hnorm : ‖(x : ℂ)‖ ≤ 1 := hi ▸ ha i
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hnorm
  obtain ⟨a₀, suf, ha0_b, hsuf0, hsuf_roots, hsuf_cost⟩ :=
    rolle_triangle_suffix (n - (c + 1)) p hp_ne hp_card hp_bound
  -- 2. Build uniform polynomial tower and history law on prefix rows 1..c
  let a' : Fin ((n - 1) + 1) → ℂ := a ∘ Fin.cast (by omega)
  obtain ⟨r, htop, hstep⟩ := uniform_polynomial_tower (n - 1) a'
  have hrow_eq := complexRowProduct_row_eq a hn r htop hstep
  have hK_ex : ∀ k : ℕ, ∃ K : Fin (k + 1) → Fin (k + 2) → ℝ,
      k < n - 1 → UniformKernel k (k + 1) K ∧ ∀ j, ∑ i, (K j i : ℂ) * r (k + 1) i = r k j := by
    intro k
    by_cases hk : k < n - 1
    · obtain ⟨_, K, h1, h2, h3, h4⟩ := hstep k hk
      refine ⟨K, fun _ => ⟨⟨h1, h2, fun i => ?_⟩, h3⟩⟩
      have h4' := h4 i
      convert h4' using 1
      push_cast; ring
    · exact ⟨fun _ _ => 0, fun h => (hk h).elim⟩
  choose K hK_prop using hK_ex
  have hK_unif : ∀ k < c - 1, UniformKernel k (k + 1) (K k) := fun k hk =>
    (hK_prop k (by omega)).1
  obtain ⟨κ, inst, L, hL_marg, hL_cost⟩ :=
    uniform_transport_actual_history_law (c - 1) (r (c - 1)) r rfl
      (fun k hk => hstep k (by omega)) K hK_unif
  letI := inst
  -- 3. Glue each prefix L.paths i (rows 1..c) with suf (rows c+1..n)
  let fullPath : κ → Fin n → ℂ := fun i idx =>
    if h : idx.val < c then L.paths i ⟨idx.val, by omega⟩
    else (suf ⟨idx.val - c, by omega⟩ : ℂ)
  have hfull_chain : ∀ i : κ, IsChain a (fullPath i) := by
    intro i idx
    dsimp [fullPath]
    split_ifs with hlt
    · -- Prefix rows 1..c
      have hact := L.actual i ⟨idx.val, by omega⟩
      -- L.actual says (row (r (c-1)) (idx.val + 1)).eval (L.paths i _) = 0
      -- and row (r (c-1)) (idx.val + 1) is proportional to complexRowProduct r idx.val,
      -- which is proportional to row a (idx.val + 1)!
      obtain ⟨C1, hC1, h1⟩ := hrow_eq idx.val (by omega)
      have hrow_rc := complexRowProduct_row_eq (r (c - 1)) (by omega) r
        (by funext j; simp) (fun k hk => hstep k (by omega)) idx.val (by omega)
      obtain ⟨C2, hC2, h2⟩ := hrow_rc
      rw [h2, Polynomial.eval_mul, Polynomial.eval_C] at hact
      have hzero : (complexRowProduct r idx.val).eval (L.paths i ⟨idx.val, by omega⟩) = 0 :=
        (mul_eq_zero.mp hact).resolve_left hC2
      rw [h1, Polynomial.eval_mul, Polynomial.eval_C, hzero, mul_zero]
    · -- Suffix rows c+1..n
      have hsr := hsuf_roots ⟨idx.val - c, by omega⟩
      have hmap := (hrows (idx.val + 1) (by omega)).1
      have heq_it : n - (c + 1) - (idx.val - c) = n - (idx.val + 1) := by omega
      rw [heq_it] at hsr
      have heval : (((Polynomial.derivative^[n - (idx.val + 1)]) p).map Complex.ofRealHom).eval
          (suf ⟨idx.val - c, by omega⟩ : ℂ) = 0 :=
        hsr.map (f := Complex.ofRealHom)
      rwa [hmap] at heval
  -- Split chainCost (fullPath i) = chainCost (L.paths i) + ‖(a₀ : ℂ) - L.paths i last‖ + S
  let S : ℝ := ∑ j : Fin (n - (c + 1)), |suf ⟨j.val + 1, by omega⟩ - suf ⟨j.val, by omega⟩|
  have hfull_cost : ∀ i : κ,
      chainCost (fullPath i) =
        chainCost (L.paths i) + ‖(a₀ : ℂ) - L.paths i (Fin.last (c - 1))‖ + S := by
    intro i
    dsimp [chainCost, S]
    -- Split Fin (n - 1) into j < c - 1, j = c - 1, and j > c - 1
    let g : ℕ → ℝ := fun j =>
      if h : j < n - 1 then ‖fullPath i ⟨j + 1, by omega⟩ - fullPath i ⟨j, by omega⟩‖ else 0
    have hsum_all : ∑ j : Fin (n - 1), ‖fullPath i ⟨j.val + 1, by omega⟩ - fullPath i ⟨j.val, by omega⟩‖ =
        ∑ j ∈ Finset.range (n - 1), g j := by
      rw [← Fin.sum_univ_eq_sum_range g]
      apply Finset.sum_congr rfl; intro j _
      simp [g, j.isLt]
    have hsplit1 : Finset.range (n - 1) =
        Finset.range (c - 1) ∪ ({c - 1} ∪ Finset.Ico c (n - 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.range (c - 1)) ({c - 1} ∪ Finset.Ico c (n - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hx1 hx2
      omega
    have hdisj2 : Disjoint ({c - 1} : Finset ℕ) (Finset.Ico c (n - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_singleton, Finset.mem_Ico] at hx1 hx2; omega
    rw [hsum_all, hsplit1, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
    have hpart1 : ∑ j ∈ Finset.range (c - 1), g j =
        ∑ j : Fin (c - 1), ‖L.paths i ⟨j.val + 1, by omega⟩ - L.paths i ⟨j.val, by omega⟩‖ := by
      rw [← Fin.sum_univ_eq_sum_range g]
      apply Finset.sum_congr rfl; intro j _
      have h1 : j.val < n - 1 := by omega
      have h2 : j.val + 1 < c := by omega
      have h3 : j.val < c := by omega
      simp [g, h1, fullPath, h2, h3]
    have hpart2 : g (c - 1) = ‖(a₀ : ℂ) - L.paths i (Fin.last (c - 1))‖ := by
      have h1 : c - 1 < n - 1 := by omega
      have h2 : ¬ (c - 1 + 1 < c) := by omega
      have h3 : c - 1 < c := by omega
      have h4 : c - 1 + 1 - c = 0 := by omega
      simp only [g, h1, dite_true, fullPath, h2, h3, dite_false]
      have hfin1 : (⟨c - 1 + 1 - c, by omega⟩ : Fin (n - (c + 1) + 1)) = 0 := by
        ext; exact h4
      have hfin2 : (⟨c - 1, by omega⟩ : Fin (c - 1 + 1)) = Fin.last (c - 1) := by
        ext; simp [Fin.last]
      rw [hfin1, hsuf0, hfin2]
    have hpart3 : ∑ j ∈ Finset.Ico c (n - 1), g j =
        ∑ j : Fin (n - (c + 1)), |suf ⟨j.val + 1, by omega⟩ - suf ⟨j.val, by omega⟩| := by
      refine Finset.sum_bij (fun j hj => ⟨j - c, by simp only [Finset.mem_Ico] at hj; omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro j1 hj1 j2 hj2 heq
        simp only [Finset.mem_Ico] at hj1 hj2
        have hval := congrArg Fin.val heq
        dsimp at hval
        omega
      · intro b _
        refine ⟨b.val + c, ?_, ?_⟩
        · simp only [Finset.mem_Ico]; omega
        · ext; simp
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        have h1 : j < n - 1 := hj.2
        have h2 : ¬ (j + 1 < c) := by omega
        have h3 : ¬ (j < c) := by omega
        simp only [g, h1, dite_true, fullPath, h2, h3, dite_false]
        have hidx1 : (⟨j + 1 - c, by omega⟩ : Fin (n - (c + 1) + 1)) = ⟨j - c + 1, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hpart1, hpart2, hpart3, add_assoc]
  -- 4. Pick minimum-cost chain over κ (κ is nonempty since ∑ L.weights = 1)
  have hκ_ne : (Finset.univ : Finset κ).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have ht := L.total
    rw [hempty, Finset.sum_empty] at ht
    norm_num at ht
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ (fun i => chainCost (fullPath i)) hκ_ne
  refine ⟨fullPath i_min, hfull_chain i_min, ?_⟩
  -- 5. Check all hypotheses of rb5_of_finite_prefix_budget!
  let u : ℂ := r 0 0
  have hu_real : u.im = 0 := by
    -- row a 1 has real coefficients and u is its unique root!
    obtain ⟨C1, hC1, h1⟩ := hrow_eq 0 (by omega)
    have hmap1 := (hrows 1 (by omega)).1
    have hdeg1 := (hrows 1 (by omega)).2.1
    have hsplit1 := Polynomial.Splits.of_natDegree_eq_one hdeg1
    obtain ⟨ur, hur⟩ := Multiset.exists_mem_of_ne_zero
      (hsplit1.roots_ne_zero (by rw [hdeg1]; decide))
    have hur_root : (row a 1).eval (ur : ℂ) = 0 := by
      rw [← hmap1]
      exact (Polynomial.isRoot_of_mem_roots hur).map (f := Complex.ofRealHom)
    rw [h1, Polynomial.eval_mul, Polynomial.eval_C] at hur_root
    have hzero := (mul_eq_zero.mp hur_root).resolve_left hC1
    dsimp [complexRowProduct] at hzero
    rw [Fintype.prod_unique] at hzero
    simp only [Fin.default_eq_zero, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hzero
    have : u = (ur : ℂ) := hzero.symm
    rw [this]; simp
  let V : ℕ → ℝ := fun k => (k + 1 : ℝ)⁻¹ * ∑ j : Fin (k + 1), ‖r k j - u‖ ^ 2
  have hV_nn : 0 ≤ V (n - 1) := by
    dsimp [V]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have huV_le1 : u.re ^ 2 + V (n - 1) ≤ 1 := by
    -- Parallel axis: (1/n) ∑ ‖a' j‖^2 = ‖u‖^2 + V (n - 1) ≤ 1
    have hcent := uniform_tower_centroid r (n - 1) hstep (n - 1) le_rfl
    have hpar : (n : ℝ)⁻¹ * ∑ j : Fin ((n - 1) + 1), ‖r (n - 1) j‖ ^ 2 = ‖u‖ ^ 2 + V (n - 1) := by
      have hexp : ∀ j : Fin ((n - 1) + 1),
          ‖r (n - 1) j‖ ^ 2 = ‖r (n - 1) j - u‖ ^ 2 + ‖u‖ ^ 2 +
            2 * ((r (n - 1) j - u) * starRingEnd ℂ u).re := by
        intro j
        have hs : r (n - 1) j = (r (n - 1) j - u) + u := by ring
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
        conv_lhs => rw [hs]
        rw [Complex.normSq_add]
      simp_rw [hexp, Finset.sum_add_distrib]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hcard_eq : (((n - 1) + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
      have hterm2 : ∑ j : Fin ((n - 1) + 1), (n : ℝ)⁻¹ * ‖u‖ ^ 2 = ‖u‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard_eq]
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        field_simp
      have hterm3 : ∑ j : Fin ((n - 1) + 1), (n : ℝ)⁻¹ * (2 * ((r (n - 1) j - u) * starRingEnd ℂ u).re) = 0 := by
        have h1 : ∑ j : Fin ((n - 1) + 1), (n : ℝ)⁻¹ * (2 * ((r (n - 1) j - u) * starRingEnd ℂ u).re) =
            2 * (((∑ j : Fin ((n - 1) + 1), ((n : ℝ)⁻¹ : ℂ) * (r (n - 1) j - u)) * starRingEnd ℂ u).re) := by
          rw [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          have : (((n : ℝ)⁻¹ : ℂ) * (r (n - 1) j - u) * starRingEnd ℂ u).re =
              (n : ℝ)⁻¹ * ((r (n - 1) j - u) * starRingEnd ℂ u).re := by
            rw [mul_assoc, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
          rw [this]; ring
        rw [h1]
        have hzero : ∑ j : Fin ((n - 1) + 1), ((n : ℝ)⁻¹ : ℂ) * (r (n - 1) j - u) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have hcent' : ∑ j : Fin ((n - 1) + 1), ((n : ℝ)⁻¹ : ℂ) * r (n - 1) j = u := by
            simpa only [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel] using hcent
          rw [hcent', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
          have hcC : (((n - 1) + 1 : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
          rw [hcC, ← mul_assoc, Complex.ofReal_natCast, mul_inv_cancel₀ hnC, one_mul, sub_self]
        rw [hzero, zero_mul, Complex.zero_re, mul_zero]
      have hterm1 : ∑ j : Fin ((n - 1) + 1), (n : ℝ)⁻¹ * ‖r (n - 1) j - u‖ ^ 2 = V (n - 1) := by
        rw [← Finset.mul_sum]
        dsimp [V]
        have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub hn]; ring
        rw [this]
      linarith
    have hnorm_u : ‖u‖ ^ 2 = u.re ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hu_real]; ring
    have havg_le1 : (n : ℝ)⁻¹ * ∑ j : Fin ((n - 1) + 1), ‖r (n - 1) j‖ ^ 2 ≤ 1 := by
      have hsum_le : ∑ j : Fin ((n - 1) + 1), ‖r (n - 1) j‖ ^ 2 ≤ (n : ℝ) := by
        calc
          ∑ j : Fin ((n - 1) + 1), ‖r (n - 1) j‖ ^ 2 ≤ ∑ _j : Fin ((n - 1) + 1), (1 : ℝ) := by
            apply Finset.sum_le_sum; intro j _
            rw [htop]
            dsimp only [a', Function.comp_apply]
            have hb := ha (Fin.cast (by omega) j)
            nlinarith [norm_nonneg (a (Fin.cast (by omega) j))]
          _ = (n : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            exact_mod_cast (show n - 1 + 1 = n by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      calc
        (n : ℝ)⁻¹ * ∑ j : Fin ((n - 1) + 1), ‖r (n - 1) j‖ ^ 2 ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := inv_mul_cancel₀ hn_pos.ne'
    linarith
  -- Variance contraction at row c - 1
  have hVc_le : V (c - 1) ≤ ((c - 1 : ℕ) : ℝ) / ((n : ℝ) - 1) * V (n - 1) := by
    have hcontr := row_variance_contraction r (n - 1) hstep (c - 1) (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      linarith
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; ring
    rw [hcast] at hcontr
    rw [div_mul_eq_mul_div, le_div_iff₀ hn1_pos]
    linarith
  -- Prefix cost bound: ∑ w_i * chainCost (L.paths i) ≤ c * √(V(n-1) / (n - 1))
  have hprefix_b : ∑ i : κ, L.weights i * chainCost (L.paths i) ≤
      (c : ℝ) * Real.sqrt (V (n - 1) / ((n : ℝ) - 1)) := by
    rw [hL_cost]
    have hstep_b : ∀ k : Fin (c - 1),
        uniformKernelCost (r k.val) (r (k.val + 1)) (K k.val) ≤
          Real.sqrt (V (k.val + 1) - V k.val) := by
      intro k
      have hk := hK_prop k.val (by omega)
      have hmarg_k : ∀ i : Fin (k.val + 2), ∑ j : Fin (k.val + 1), (k.val + 1 : ℝ)⁻¹ * K k.val j i = (k.val + 2 : ℝ)⁻¹ := by
        intro i; convert hk.1.2.2 i using 1; push_cast; ring
      have h := uniformKernelCost_le_sqrt_var_diff (r k.val) (r (k.val + 1)) (K k.val) u
        hk.1.1 hk.1.2.1 hk.2 hmarg_k
      convert h using 2
      dsimp [V]; push_cast; ring
    have hsum1 : ∑ k : Fin (c - 1), uniformKernelCost (r k.val) (r (k.val + 1)) (K k.val) ≤
        ∑ k : Fin (c - 1), Real.sqrt (V (k.val + 1) - V k.val) :=
      Finset.sum_le_sum (fun k _ => hstep_b k)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin (c - 1) => (1 : ℝ))
      (fun k : Fin (c - 1) => Real.sqrt (V (k.val + 1) - V k.val))
    have hdiff_nn : ∀ k : Fin (c - 1), 0 ≤ V (k.val + 1) - V k.val := by
      intro k
      have hk := hK_prop k.val (by omega)
      have hmarg_k : ∀ i : Fin (k.val + 2), ∑ j : Fin (k.val + 1), (k.val + 1 : ℝ)⁻¹ * K k.val j i = (k.val + 2 : ℝ)⁻¹ := by
        intro i; convert hk.1.2.2 i using 1; push_cast; ring
      have horth := uniform_step_orthogonality (r k.val) (r (k.val + 1)) (K k.val) u
        hk.1.1 hk.1.2.1 hk.2 hmarg_k
      have hnn : 0 ≤ ∑ j : Fin (k.val + 1), (k.val + 1 : ℝ)⁻¹ *
          (∑ i : Fin (k.val + 2), K k.val j i * ‖r (k.val + 1) i - r k.val j‖ ^ 2) :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg (fun i _ => mul_nonneg (hk.1.1 j i) (sq_nonneg _))))
      have hVeq : V (k.val + 1) - V k.val =
          ((k.val + 2 : ℝ)⁻¹ * ∑ i : Fin (k.val + 2), ‖r (k.val + 1) i - u‖ ^ 2) -
          ((k.val + 1 : ℝ)⁻¹ * ∑ j : Fin (k.val + 1), ‖r k.val j - u‖ ^ 2) := by
        dsimp [V]; push_cast; ring
      linarith
    have htelesc : ∑ k : Fin (c - 1), (V (k.val + 1) - V k.val) = V (c - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => V (k + 1) - V k), Finset.sum_range_sub V (c - 1)]
      have hV0 : V 0 = 0 := by dsimp [V]; simp [u]
      rw [hV0, sub_zero]
    have hsum2 : ∑ k : Fin (c - 1), Real.sqrt (V (k.val + 1) - V k.val) ≤
        Real.sqrt (((c - 1 : ℕ) : ℝ) * V (c - 1)) := by
      apply Real.le_sqrt_of_sq_le
      have h1 : ∑ k : Fin (c - 1), (1 : ℝ) * Real.sqrt (V (k.val + 1) - V k.val) =
          ∑ k : Fin (c - 1), Real.sqrt (V (k.val + 1) - V k.val) := by simp
      have h2 : ∑ _k : Fin (c - 1), (1 : ℝ) ^ 2 = ((c - 1 : ℕ) : ℝ) := by simp
      have h3 : ∑ k : Fin (c - 1), (Real.sqrt (V (k.val + 1) - V k.val)) ^ 2 = V (c - 1) := by
        simp_rw [fun k : Fin (c - 1) => Real.sq_sqrt (hdiff_nn k)]
        exact htelesc
      rw [h1, h2, h3] at hcs
      exact hcs
    have hsum3 : Real.sqrt (((c - 1 : ℕ) : ℝ) * V (c - 1)) ≤
        (c : ℝ) * Real.sqrt (V (n - 1) / ((n : ℝ) - 1)) := by
      have hc1_le : ((c - 1 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.sub_le c 1
      have hsq : ((c - 1 : ℕ) : ℝ) * V (c - 1) ≤ (c : ℝ) ^ 2 * (V (n - 1) / ((n : ℝ) - 1)) := by
        have h1 : ((c - 1 : ℕ) : ℝ) * V (c - 1) ≤
            ((c - 1 : ℕ) : ℝ) * (((c - 1 : ℕ) : ℝ) / ((n : ℝ) - 1) * V (n - 1)) :=
          mul_le_mul_of_nonneg_left hVc_le (Nat.cast_nonneg _)
        have h2 : ((c - 1 : ℕ) : ℝ) * (((c - 1 : ℕ) : ℝ) / ((n : ℝ) - 1) * V (n - 1)) =
            ((c - 1 : ℕ) : ℝ) ^ 2 * (V (n - 1) / ((n : ℝ) - 1)) := by ring
        have h3 : ((c - 1 : ℕ) : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (c - 1)]
        have h4 : 0 ≤ V (n - 1) / ((n : ℝ) - 1) := by
          apply div_nonneg hV_nn
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
          linarith
        nlinarith
      calc
        Real.sqrt (((c - 1 : ℕ) : ℝ) * V (c - 1))
            ≤ Real.sqrt ((c : ℝ) ^ 2 * (V (n - 1) / ((n : ℝ) - 1))) := Real.sqrt_le_sqrt hsq
        _ = (c : ℝ) * Real.sqrt (V (n - 1) / ((n : ℝ) - 1)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg c)]
    exact hsum1.trans (hsum2.trans hsum3)
  -- Endpoint norm bound: ∑ w_i * ‖L.paths i last‖ ≤ √(u.re^2 + c * V(n-1) / (n - 1))
  have hendpoint_b : ∑ i : κ, L.weights i * ‖L.paths i (Fin.last (c - 1))‖ ≤
      Real.sqrt (u.re ^ 2 + (c : ℝ) * V (n - 1) / ((n : ℝ) - 1)) := by
    apply Real.le_sqrt_of_sq_le
    -- Cauchy-Schwarz: (∑ w_i * ‖Z_i‖)^2 ≤ ∑ w_i * ‖Z_i‖^2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : κ => Real.sqrt (L.weights i))
      (fun i : κ => Real.sqrt (L.weights i) * ‖L.paths i (Fin.last (c - 1))‖)
    have h1 : ∑ i : κ, Real.sqrt (L.weights i) * (Real.sqrt (L.weights i) * ‖L.paths i (Fin.last (c - 1))‖) =
        ∑ i : κ, L.weights i * ‖L.paths i (Fin.last (c - 1))‖ := by
      apply Finset.sum_congr rfl; intro i _
      rw [← mul_assoc, Real.mul_self_sqrt (L.nonneg i)]
    have h2 : ∑ i : κ, (Real.sqrt (L.weights i)) ^ 2 = 1 := by
      simp_rw [fun i => Real.sq_sqrt (L.nonneg i), L.total]
    have h3 : ∑ i : κ, (Real.sqrt (L.weights i) * ‖L.paths i (Fin.last (c - 1))‖) ^ 2 =
        ∑ i : κ, L.weights i * ‖L.paths i (Fin.last (c - 1))‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro i _
      rw [mul_pow, Real.sq_sqrt (L.nonneg i)]
    rw [h1, h2, one_mul, h3] at hcs
    -- By uniform marginal: ∑ w_i * ‖Z_i‖^2 = (1/c) ∑ ‖r(c-1) j‖^2 = u.re^2 + V(c-1)
    have hmarg_sq := hL_marg (fun z : ℂ => ‖z‖ ^ 2)
    have hpar_c : ∑ j : Fin ((c - 1) + 1), (((c - 1 : ℕ) + 1 : ℝ)⁻¹) * ‖r (c - 1) j‖ ^ 2 =
        u.re ^ 2 + V (c - 1) := by
      have hcent := uniform_tower_centroid r (n - 1) hstep (c - 1) (by omega)
      have hexp : ∀ j : Fin ((c - 1) + 1),
          ‖r (c - 1) j‖ ^ 2 = ‖r (c - 1) j - u‖ ^ 2 + ‖u‖ ^ 2 +
            2 * ((r (c - 1) j - u) * starRingEnd ℂ u).re := by
        intro j
        have hs : r (c - 1) j = (r (c - 1) j - u) + u := by ring
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
        conv_lhs => rw [hs]
        rw [Complex.normSq_add]
      simp_rw [hexp, mul_add, Finset.sum_add_distrib]
      have hc_eq : ((c - 1 : ℕ) : ℝ) + 1 = (c : ℝ) := by rw [Nat.cast_sub h1c]; ring
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
      have ht1 : ∑ j : Fin ((c - 1) + 1), (((c - 1 : ℕ) + 1 : ℝ)⁻¹) * ‖r (c - 1) j - u‖ ^ 2 = V (c - 1) := by
        rw [← Finset.mul_sum]
      have ht2 : ∑ j : Fin ((c - 1) + 1), (((c - 1 : ℕ) + 1 : ℝ)⁻¹) * ‖u‖ ^ 2 = u.re ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : (((c - 1) + 1 : ℕ) : ℝ) = ((c - 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [this, ← mul_assoc, mul_inv_cancel₀ (by linarith : ((c - 1 : ℕ) : ℝ) + 1 ≠ 0), one_mul]
        rw [Complex.sq_norm, Complex.normSq_apply, hu_real]; ring
      have ht3 : ∑ j : Fin ((c - 1) + 1), (((c - 1 : ℕ) + 1 : ℝ)⁻¹) * (2 * ((r (c - 1) j - u) * starRingEnd ℂ u).re) = 0 := by
        have h1' : ∑ j : Fin ((c - 1) + 1), (((c - 1 : ℕ) + 1 : ℝ)⁻¹) * (2 * ((r (c - 1) j - u) * starRingEnd ℂ u).re) =
            2 * (((∑ j : Fin ((c - 1) + 1), (((c - 1 : ℕ) + 1 : ℝ)⁻¹ : ℂ) * (r (c - 1) j - u)) * starRingEnd ℂ u).re) := by
          rw [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          have : ((((c - 1 : ℕ) + 1 : ℝ)⁻¹ : ℂ) * (r (c - 1) j - u) * starRingEnd ℂ u).re =
              (((c - 1 : ℕ) + 1 : ℝ)⁻¹) * ((r (c - 1) j - u) * starRingEnd ℂ u).re := by
            rw [mul_assoc, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
          rw [this]; ring
        rw [h1']
        have hzero : ∑ j : Fin ((c - 1) + 1), (((c - 1 : ℕ) + 1 : ℝ)⁻¹ : ℂ) * (r (c - 1) j - u) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          rw [hcent, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hcC : (((c - 1 : ℕ) + 1 : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast (by linarith : ((c - 1 : ℕ) : ℝ) + 1 ≠ 0)
          have hcastC : (((c - 1) + 1 : ℕ) : ℂ) = (((c - 1 : ℕ) + 1 : ℝ) : ℂ) := by push_cast; ring
          rw [hcastC, ← mul_assoc, mul_inv_cancel₀ hcC, one_mul, sub_self]
        rw [hzero, zero_mul, Complex.zero_re, mul_zero]
      linarith
    have hVc_le2 : V (c - 1) ≤ (c : ℝ) * V (n - 1) / ((n : ℝ) - 1) := by
      have hc1_le : ((c - 1 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.sub_le c 1
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        linarith
      calc
        V (c - 1) ≤ ((c - 1 : ℕ) : ℝ) / ((n : ℝ) - 1) * V (n - 1) := hVc_le
        _ ≤ (c : ℝ) / ((n : ℝ) - 1) * V (n - 1) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc1_le hn1_pos.le) hV_nn
        _ = (c : ℝ) * V (n - 1) / ((n : ℝ) - 1) := by ring
    have heq_m : ∑ i : κ, L.weights i * ‖L.paths i (Fin.last (c - 1))‖ ^ 2 = u.re ^ 2 + V (c - 1) := by
      rw [hmarg_sq, hpar_c]
    linarith
  -- Apply rb5_of_finite_prefix_budget!
  exact rb5_of_finite_prefix_budget L.weights (fun i => chainCost (L.paths i))
    (fun i => L.paths i (Fin.last (c - 1))) a₀ S (chainCost (fullPath i_min))
    ((n : ℝ) - 1) (c : ℝ) u.re (V (n - 1))
    L.nonneg L.total
    (fun i => by rw [← hfull_cost i]; exact hi_min i (Finset.mem_univ i))
    hsuf_cost hprefix_b hendpoint_b
    (Nat.cast_nonneg c)
    (by
      have : (c : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hnc
      linarith)
    hV_nn huV_le1

end AlmostRealRB5

theorem solution {n : ℕ} (a : Fin n → ℂ)
    (hn : 1 ≤ n) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hr : RealCoefficients a) (hc : nonrealCount a ≤ 6) :
    ∃ z : Fin n → ℂ, IsChain a z ∧ chainCost z < (7 : ℝ) / 2 := by
  by_cases hsmall : n ≤ 13
  · obtain ⟨z, hz, hcost⟩ := exists_chain_cost_le_sqrt (by omega) a ha
    refine ⟨z, hz, lt_of_le_of_lt hcost ?_⟩
    have hle : ((n - 1 : ℕ) : ℝ) ≤ 12 := by exact_mod_cast (show n - 1 ≤ 12 by omega)
    calc
      Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt 12 := Real.sqrt_le_sqrt hle
      _ < Real.sqrt (((7 : ℝ) / 2) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = (7 : ℝ) / 2 := Real.sqrt_sq (by norm_num)
  · obtain ⟨z, hz, hcost⟩ := AlmostRealRB5.almostReal_rb5_master a hn ha hr 6 hc (by omega) (by omega)
    have hn14 : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 14 ≤ n by omega)
    have hthr := (rb5_thresholds ((n : ℝ) - 1) 6 (by norm_num)).2.1 (by linarith) le_rfl
    exact ⟨z, hz, lt_of_le_of_lt (by simpa using hcost) hthr⟩
