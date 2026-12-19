-- Prove2me | solution 1 for ProperEqExtensive.L56.one_player_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:19:21.05524+00:00
-- url     : https://prove2.me/submissions/c6a6ea19-3295-4525-bc03-9541d0e505df

import Mathlib
import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2
import Theorems.hex_dd.hex_c5.Thm_ProperEqExtensive_Sec21_seqPoly_bounds
import Theorems.hex_37.hex_9d.Thm_ProperEqExtensive_Sec4_ustar_parent_eq_max
import Theorems.hex_cb.hex_fc.Thm_ProperEqExtensive_Sec4_ustar_root_isGreatest
import Theorems.hex_0d.hex_c7.Thm_ProperEqExtensive_Sec4_ustar_attained
import Theorems.hex_14.hex_6a.Thm_ProperEqExtensive_L41_lp4_feasible

namespace ProperEqExtensive.OPR

open ProperEqExtensive Filter Topology

attribute [local instance] Classical.propDecidable

noncomputable def topMass (T : TFDP) (u x : Fin T.m → ℝ) (j : Fin T.k) : ℝ :=
  ∑ τ ∈ (T.acts j).filter (fun τ => T.ustar u τ = T.ustar u (T.parent j)), x τ

noncomputable def surg (T : TFDP) (u x : Fin T.m → ℝ) (σ : Fin T.m) : ℝ :=
  match h : T.dec σ with
  | none => 1
  | some j => if T.ustar u σ = T.ustar u (T.parent j) then
      surg T u x (T.parent j) * x σ / topMass T u x j else 0
termination_by T.depth σ
decreasing_by exact T.depth_lt σ j h

section
variable (T : TFDP) (u x : Fin T.m → ℝ)

lemma surg_root : surg T u x T.root = 1 := by
  have h0 : T.dec T.root = none := (T.dec_eq_none_iff _).2 rfl
  rw [surg]; split
  · rfl
  · simp_all

lemma surg_some (σ : Fin T.m) (j : Fin T.k) (h : T.dec σ = some j) :
    surg T u x σ = if T.ustar u σ = T.ustar u (T.parent j) then
      surg T u x (T.parent j) * x σ / topMass T u x j else 0 := by
  rw [surg]; split
  · simp_all
  · rename_i j' h'
    rw [h] at h'; cases h'; rfl

lemma depth_induction {P : Fin T.m → Prop} (hroot : P T.root)
    (hstep : ∀ σ j, T.dec σ = some j → P (T.parent j) → P σ) : ∀ σ, P σ := by
  intro σ
  induction' hn : T.depth σ using Nat.strong_induction_on with n ih generalizing σ
  cases hd : T.dec σ with
  | none => rw [(T.dec_eq_none_iff σ).1 hd]; exact hroot
  | some j => exact hstep σ j hd (ih _ (hn ▸ T.depth_lt σ j hd) _ rfl)

lemma anc_depth {a b : Fin T.m} (h : T.Anc a b) : T.depth a ≤ T.depth b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    obtain ⟨j, hj, rfl⟩ := hbc
    exact ih.trans (T.depth_lt _ j hj).le

lemma mem_acts {j : Fin T.k} {σ : Fin T.m} (h : σ ∈ T.acts j) : T.dec σ = some j :=
  (Finset.mem_filter.1 h).2

lemma ustar_le_root (σ : Fin T.m) : T.ustar u σ ≤ T.ustar u T.root := by
  obtain ⟨y, hy, -, hip, -⟩ := Sec4.ustar_attained T u σ
  rw [← hip]
  exact (Sec4.ustar_root_isGreatest T u).2 ⟨y, hy, rfl⟩

end

section floor
variable (T : TFDP) (u x : Fin T.m → ℝ) (ε : ℝ)
  (hmem : x ∈ T.seqPoly) (hpos : ∀ σ, 0 < x σ)
  (hrat : ∀ σ σ', T.ustar u σ < T.ustar u σ' → x σ ≤ ε * x σ')
include hpos

lemma topMass_pos (j : Fin T.k) : 0 < topMass T u x j := by
  obtain ⟨a, ha, haeq⟩ := (Sec4.ustar_parent_eq_max T u j).2
  have hmemf : a ∈ (T.acts j).filter (fun τ => T.ustar u τ = T.ustar u (T.parent j)) :=
    Finset.mem_filter.2 ⟨ha, haeq⟩
  exact lt_of_lt_of_le (hpos a)
    (Finset.single_le_sum (fun τ _ => (hpos τ).le) hmemf)

lemma surg_nonneg : ∀ σ, 0 ≤ surg T u x σ := by
  refine depth_induction T (by rw [surg_root]; norm_num) ?_
  intro σ j hd ih
  rw [surg_some T u x σ j hd]; split_ifs
  · exact div_nonneg (mul_nonneg ih (hpos σ).le) (topMass_pos T u x hpos j).le
  · exact le_rfl

lemma surg_flow (j : Fin T.k) : ∑ σ ∈ T.acts j, surg T u x σ = surg T u x (T.parent j) := by
  rw [Finset.sum_congr rfl (fun σ hσ => surg_some T u x σ j (mem_acts T hσ)), ← Finset.sum_filter]
  have hM := topMass_pos T u x hpos j
  simp_rw [mul_div_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_div]
  show surg T u x (T.parent j) * (topMass T u x j / topMass T u x j) = _
  rw [div_self hM.ne', mul_one]

lemma surg_mem : surg T u x ∈ T.seqPoly :=
  ⟨surg_root T u x, fun j => (surg_flow T u x hpos j).symm, surg_nonneg T u x hpos⟩

lemma surg_support : ∀ σ, surg T u x σ ≠ 0 → T.ustar u σ = T.ustar u T.root := by
  refine depth_induction T (fun _ => rfl) ?_
  intro σ j hd ih hne
  rw [surg_some T u x σ j hd] at hne
  split_ifs at hne with hc
  · rw [hc]
    apply ih
    intro h0; apply hne; rw [h0]; simp
  · exact absurd rfl hne

include hmem hrat

lemma subopt_small (σ : Fin T.m) (h : T.ustar u σ < T.ustar u T.root) : x σ ≤ ε := by
  have := hrat σ T.root h
  rwa [hmem.1, mul_one] at this

lemma surg_err (hε : 0 ≤ ε) : ∀ σ, |surg T u x σ - x σ| ≤
    ((Finset.univ.filter (fun τ => T.Anc τ σ)).card : ℝ) * (T.m * ε) := by
  refine depth_induction T ?_ ?_
  · rw [surg_root, hmem.1]; simp; positivity
  intro σ j hd ih
  set p := T.parent j
  have hcard : ((Finset.univ.filter (fun τ => T.Anc τ p)).card : ℝ) + 1 ≤
      (Finset.univ.filter (fun τ => T.Anc τ σ)).card := by
    have : (Finset.univ.filter (fun τ => T.Anc τ p)) ⊂ (Finset.univ.filter (fun τ => T.Anc τ σ)) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩, ?_⟩
        intro hs
        have h1 := anc_depth T (Finset.mem_filter.1 hs).2
        have h2 : T.depth p < T.depth σ := T.depth_lt σ j hd
        omega
      · intro τ hτ
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          Relation.ReflTransGen.tail (Finset.mem_filter.1 hτ).2 ⟨j, hd, rfl⟩⟩
    exact_mod_cast Finset.card_lt_card this
  have hmε : ε ≤ T.m * ε := by
    have : (1 : ℝ) ≤ T.m := by
      have : 0 < T.m := Fin.pos σ
      exact_mod_cast this
    nlinarith
  have hmε0 : 0 ≤ (T.m : ℝ) * ε := by positivity
  rw [surg_some T u x σ j hd]
  split_ifs with hc
  · -- locally optimal action
    set M := topMass T u x j
    have hM := topMass_pos T u x hpos j
    have hxσM : x σ ≤ M := Finset.single_le_sum (fun τ _ => (hpos τ).le)
      (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, hc⟩)
    have hflow : x p = M + ∑ τ ∈ (T.acts j).filter
        (fun τ => ¬ T.ustar u τ = T.ustar u (T.parent j)), x τ := by
      rw [hmem.2.1 j]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hrest : ∑ τ ∈ (T.acts j).filter
        (fun τ => ¬ T.ustar u τ = T.ustar u (T.parent j)), x τ ≤ T.m * ε := by
      calc _ ≤ ∑ τ ∈ (T.acts j).filter
            (fun τ => ¬ T.ustar u τ = T.ustar u (T.parent j)), ε := by
            apply Finset.sum_le_sum
            intro τ hτ
            obtain ⟨hτa, hτn⟩ := Finset.mem_filter.1 hτ
            apply subopt_small T u x ε hmem hpos hrat
            have hle := (Sec4.ustar_parent_eq_max T u j).1 τ hτa
            exact lt_of_lt_of_le (lt_of_le_of_ne hle hτn) (ustar_le_root T u _)
        _ = _ * ε := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ T.m * ε := by
            apply mul_le_mul_of_nonneg_right _ hε
            have : ((T.acts j).filter (fun τ => ¬ T.ustar u τ = T.ustar u (T.parent j))).card ≤ T.m := by
              simpa using Finset.card_le_univ ((T.acts j).filter
                (fun τ => ¬ T.ustar u τ = T.ustar u (T.parent j)))
            exact_mod_cast this
    have hrest0 : 0 ≤ ∑ τ ∈ (T.acts j).filter
        (fun τ => ¬ T.ustar u τ = T.ustar u (T.parent j)), x τ :=
      Finset.sum_nonneg (fun τ _ => (hpos τ).le)
    have heq : surg T u x p * x σ / M - x σ = (x σ / M) * (surg T u x p - M) := by
      rw [div_mul_eq_mul_div, eq_div_iff hM.ne', sub_mul, div_mul_cancel₀ _ hM.ne']; ring
    rw [heq, abs_mul, abs_of_nonneg (div_nonneg (hpos σ).le hM.le)]
    have hr1 : x σ / M ≤ 1 := (div_le_one hM).2 hxσM
    have h2 : |surg T u x p - M| ≤ |surg T u x p - x p| + T.m * ε := by
      calc |surg T u x p - M| = |(surg T u x p - x p) + (x p - M)| := by ring_nf
        _ ≤ |surg T u x p - x p| + |x p - M| := abs_add_le _ _
        _ ≤ _ := by
          gcongr
          rw [abs_of_nonneg (by linarith)]; linarith
    calc x σ / M * |surg T u x p - M| ≤ 1 * |surg T u x p - M| :=
          mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
      _ ≤ |surg T u x p - x p| + T.m * ε := by rw [one_mul]; exact h2
      _ ≤ _ := by nlinarith
  · -- suboptimal action: removed
    have hlt : T.ustar u σ < T.ustar u T.root := by
      have hle := (Sec4.ustar_parent_eq_max T u j).1 σ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩)
      exact lt_of_lt_of_le (lt_of_le_of_ne hle hc) (ustar_le_root T u _)
    have := subopt_small T u x ε hmem hpos hrat σ hlt
    rw [zero_sub, abs_neg, abs_of_pos (hpos σ)]
    have h0 : (0 : ℝ) ≤ (Finset.univ.filter (fun τ => T.Anc τ p)).card := by positivity
    nlinarith

lemma surg_err' (hε : 0 ≤ ε) (σ : Fin T.m) : |surg T u x σ - x σ| ≤ (T.m : ℝ) ^ 2 * ε := by
  have h := surg_err T u x ε hmem hpos hrat hε σ
  have hc : ((Finset.univ.filter (fun τ => T.Anc τ σ)).card : ℝ) ≤ T.m := by
    exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  have : (0 : ℝ) ≤ T.m * ε := by positivity
  nlinarith

end floor

theorem main (Γ : EFG) (hΓ : Γ.n = 1) (ε : ℝ) (hε : 0 < ε) (x : Γ.Profile)
    (hx : Γ.IsEpsSeqProperEqFloor ε x) :
    ∃ xs : Γ.Profile, Γ.IsNFProperEqPoint xs ∧ Γ.profDist x xs ≤ (Γ.dim : ℝ) ^ 3 * ε := by
  have hpos : ∀ i σ, 0 < x i σ := fun i σ =>
    lt_of_lt_of_le (by have := (hx i).2.1 σ; positivity) ((hx i).2.1 σ)
  set xs : Γ.Profile := fun i => surg (Γ.T i) (Γ.uvec i x) (x i) with hxs
  refine ⟨xs, ?_, ?_⟩
  · -- properness via sequential properness
    have hu : ∀ i (z : Γ.Profile), Γ.uvec i z = Γ.uvec i x := by
      intro i z
      have he : (Finset.univ.erase i : Finset (Fin Γ.n)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro j hj
        apply (Finset.mem_erase.1 hj).1
        apply Fin.ext
        have := j.isLt; have := i.isLt; omega
      funext σ
      simp only [EFG.uvec, he, Finset.prod_empty]
    apply ((theorem_4_2).2 Γ xs).1
    set η : ℕ → ℝ := fun t => (1 / 2) * (1 / ((t : ℝ) + 1)) with hη
    have hη0 : ∀ t, 0 < η t := fun t => by simp only [hη]; positivity
    have hη1 : ∀ t, η t ≤ 1 / 2 := fun t => by
      simp only [hη]
      have : 1 / ((t : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
      linarith
    have hηlim : Tendsto η atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
      simpa [hη] using this
    have hy : ∀ t i, ∃ y, (Γ.T i).IsSeqProperBRFloor (Γ.uvec i x) (η t) y := fun t i =>
      L41.lp4_feasible (Γ.T i) (Γ.uvec i x) (η t) (hη0 t) (by linarith [hη1 t])
    choose y hyspec using hy
    refine ⟨fun t i σ => (1 - η t) * xs i σ + η t * y t i σ, η, hη0, hηlim, ?_, ?_⟩
    · rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro σ
      have hyb : ∀ t, 0 ≤ y t i σ ∧ y t i σ ≤ 1 :=
        fun t => (Sec21.seqPoly_bounds _ _ (hyspec t i).1).1 σ
      have h1 : Tendsto (fun t => (1 - η t) * xs i σ) atTop (𝓝 ((1 - 0) * xs i σ)) :=
        ((tendsto_const_nhds.sub hηlim).mul tendsto_const_nhds)
      have h2 : Tendsto (fun t => η t * y t i σ) atTop (𝓝 0) := by
        apply squeeze_zero (fun t => mul_nonneg (hη0 t).le (hyb t).1)
          (fun t => mul_le_of_le_one_right (hη0 t).le (hyb t).2) hηlim
      simpa using h1.add h2
    · intro t i
      rw [hu]
      have hxsm : xs i ∈ (Γ.T i).seqPoly :=
        surg_mem (Γ.T i) (Γ.uvec i x) (x i) (hpos i)
      have hym := (hyspec t i).1
      have hyp : ∀ σ, 0 < y t i σ := fun σ =>
        lt_of_lt_of_le (pow_pos (div_pos (hη0 t) two_pos) _) ((hyspec t i).2.1 σ)
      have hxs0 : ∀ σ, 0 ≤ xs i σ := surg_nonneg (Γ.T i) (Γ.uvec i x) (x i) (hpos i)
      refine ⟨⟨?_, fun j => ?_, fun σ => ?_⟩, fun σ => ?_, fun σ σ' hlt => ?_⟩
      · show (1 - η t) * xs i (Γ.T i).root + η t * y t i (Γ.T i).root = 1
        rw [hxsm.1, hym.1]; ring
      · show (1 - η t) * xs i _ + η t * y t i _ = ∑ σ ∈ _, ((1 - η t) * xs i σ + η t * y t i σ)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hxsm.2.1 j, ← hym.2.1 j]
      · have := hη1 t
        have := hxs0 σ; have := hym.2.2 σ; have := hη0 t
        show 0 ≤ (1 - η t) * xs i σ + η t * y t i σ
        exact add_nonneg (mul_nonneg (by linarith) (hxs0 σ)) (mul_nonneg (hη0 t).le (hym.2.2 σ))
      · have := hη1 t; have := hxs0 σ; have := hyp σ; have := hη0 t
        show 0 < (1 - η t) * xs i σ + η t * y t i σ
        have : 0 ≤ (1 - η t) * xs i σ := mul_nonneg (by linarith) (hxs0 σ)
        nlinarith
      · show (1 - η t) * xs i σ + η t * y t i σ ≤ η t * ((1 - η t) * xs i σ' + η t * y t i σ')
        have hσ0 : xs i σ = 0 := by
          by_contra hne
          have := surg_support (Γ.T i) (Γ.uvec i x) (x i) (hpos i) σ hne
          have := ustar_le_root (Γ.T i) (Γ.uvec i x) σ'
          linarith
        rw [hσ0, mul_zero, zero_add]
        have hr := (hyspec t i).2.2 σ σ' hlt
        have := hη1 t; have := hη0 t
        have : 0 ≤ (1 - η t) * xs i σ' := mul_nonneg (by linarith) (hxs0 σ')
        nlinarith
  · -- distance
    have hterm : ∀ i σ, (x i σ - xs i σ) ^ 2 ≤ ((Γ.dim : ℝ) ^ 2 * ε) ^ 2 := by
      intro i σ
      have h := surg_err' (Γ.T i) (Γ.uvec i x) (x i) ε (hx i).1 (hpos i) (hx i).2.2 hε.le σ
      have hm : ((Γ.T i).m : ℝ) ≤ Γ.dim := by
        have : (Γ.T i).m ≤ Γ.dim := by
          unfold EFG.dim
          exact Finset.single_le_sum (f := fun i => (Γ.T i).m) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
        exact_mod_cast this
      have h2 : |x i σ - xs i σ| ≤ (Γ.dim : ℝ) ^ 2 * ε := by
        rw [abs_sub_comm]
        refine h.trans ?_
        gcongr
      have := abs_nonneg (x i σ - xs i σ)
      rw [← sq_abs]
      exact pow_le_pow_left₀ this h2 2
    have hsum : ∑ i, ∑ σ, (x i σ - xs i σ) ^ 2 ≤ ((Γ.dim : ℝ) ^ 3 * ε) ^ 2 := by
      calc ∑ i, ∑ σ, (x i σ - xs i σ) ^ 2 ≤ ∑ i, ∑ σ : Fin (Γ.T i).m, ((Γ.dim : ℝ) ^ 2 * ε) ^ 2 :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun σ _ => hterm i σ))
        _ = (Γ.dim : ℝ) * ((Γ.dim : ℝ) ^ 2 * ε) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← Finset.sum_mul]; unfold EFG.dim; push_cast; ring
        _ ≤ ((Γ.dim : ℝ) ^ 3 * ε) ^ 2 := by
            rcases Nat.eq_zero_or_pos Γ.dim with h0 | h0
            · rw [h0]; simp
            · have h1 : (1 : ℝ) ≤ Γ.dim := by exact_mod_cast h0
              have : (Γ.dim : ℝ) ^ 5 ≤ (Γ.dim : ℝ) ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
              have : 0 ≤ ε ^ 2 := sq_nonneg ε
              nlinarith
    unfold EFG.profDist
    calc Real.sqrt _ ≤ Real.sqrt (((Γ.dim : ℝ) ^ 3 * ε) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = _ := Real.sqrt_sq (by positivity)

end ProperEqExtensive.OPR

open ProperEqExtensive in
theorem solution (Γ : EFG) (hΓ : Γ.n = 1) (ε : ℝ) (hε : 0 < ε) (x : Γ.Profile)
    (hx : Γ.IsEpsSeqProperEqFloor ε x) :
    ∃ xs : Γ.Profile, Γ.IsNFProperEqPoint xs ∧ Γ.profDist x xs ≤ (Γ.dim : ℝ) ^ 3 * ε :=
  ProperEqExtensive.OPR.main Γ hΓ ε hε x hx
