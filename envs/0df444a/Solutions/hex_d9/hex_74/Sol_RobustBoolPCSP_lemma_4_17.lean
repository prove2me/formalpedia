-- Prove2me | solution 1 for RobustBoolPCSP.lemma_4_17
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T14:04:08.809161+00:00
-- url     : https://prove2.me/submissions/3673591e-dd4c-48d1-ae1c-72d89f8c901c

import Mathlib
import Definitions.hex_a2.hex_48.Def_SymBoolPCSP_CFixing_Basic

set_option autoImplicit false

namespace RobustBoolPCSP

open SymBoolPCSP.CFixing

section
variable {n : ℕ}

/-- Integer indicator of a Boolean vector. -/
def rbIndv (r : Fin n → Bool) : Fin n → ℤ := fun c => if r c then 1 else 0

/-- Alternating column sums of an `L × n` Boolean matrix. -/
def rbAlt {L : ℕ} (M : Fin L → Fin n → Bool) (c : Fin n) : ℤ :=
  ∑ i : Fin L, (-1 : ℤ) ^ (i : ℕ) * (if M i c then 1 else 0)

/-- Achievable alternating-sum vectors. -/
def rbAch (P : Set (Fin n → Bool)) (v : Fin n → ℤ) : Prop :=
  ∃ L : ℕ, Odd L ∧ ∃ M : Fin L → Fin n → Bool, (∀ l, M l ∈ P) ∧ ∀ c, rbAlt M c = v c

theorem rb_ach_single {P : Set (Fin n → Bool)} {r : Fin n → Bool} (hr : r ∈ P) :
    rbAch P (rbIndv r) :=
  ⟨1, odd_one, fun _ => r, fun _ => hr, fun c => by simp [rbAlt, rbIndv]⟩

theorem rb_ach_step {P : Set (Fin n → Bool)} {v : Fin n → ℤ} (hv : rbAch P v)
    {u w : Fin n → Bool} (hu : u ∈ P) (hw' : w ∈ P) :
    rbAch P (v + rbIndv u - rbIndv w) := by
  obtain ⟨L, hL, M, hM, hMv⟩ := hv
  refine ⟨L + 2, by obtain ⟨m, rfl⟩ := hL; exact ⟨m + 1, by ring⟩,
    Fin.snoc (Fin.snoc M w) u, ?_, ?_⟩
  · intro l
    refine Fin.lastCases ?_ (fun l => ?_) l
    · simpa using hu
    · rw [Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun l => ?_) l
      · simpa using hw'
      · rw [Fin.snoc_castSucc]; exact hM l
  · intro c
    have hodd : (-1 : ℤ) ^ L = -1 := hL.neg_one_pow
    simp only [rbAlt, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.coe_castSucc, Fin.val_last]
    have := hMv c
    simp only [rbAlt] at this
    rw [this]
    simp only [Pi.add_apply, Pi.sub_apply, rbIndv, pow_succ, hodd]
    ring

theorem rb_ach_image {P : Set (Fin n → Bool)} {v : Fin n → ℤ} (hv : rbAch P v) :
    (fun c => decide (0 < v c)) ∈ ATImage P := by
  obtain ⟨L, hL, M, hM, hMv⟩ := hv
  refine ⟨L, hL, M, hM, ?_⟩
  funext c
  simp only [AT]
  rw [← hMv c]
  rfl

theorem rb_card_indicator (U : Finset (Fin n)) : hw (fun c => decide (c ∈ U)) = U.card := by
  unfold hw; congr 1; ext c; simp

/-- A weight-`a` vector exists for `a ≤ n`. -/
theorem rb_level_exists {a : ℕ} (ha : a ≤ n) : ∃ r : Fin n → Bool, hw r = a := by
  obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := a) (by simpa using ha)
  exact ⟨fun c => decide (c ∈ U), by rw [rb_card_indicator, hU]⟩

/-- Elementary zero-sum moves, using two weight-`a` rows. -/
theorem rb_ach_move {P : Set (Fin n → Bool)} {a : ℕ} (ha0 : 0 < a) (han : a < n)
    (hP : ∀ r : Fin n → Bool, hw r = a → r ∈ P) {v : Fin n → ℤ} (hv : rbAch P v)
    (p q : Fin n) (hpq : p ≠ q) :
    rbAch P (v + fun c => (if c = p then 1 else 0) - (if c = q then 1 else 0)) := by
  classical
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n)).erase p |>.erase q) (n := a - 1) (by
      rw [Finset.card_erase_of_mem (by simp [Ne.symm hpq]), Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
  have hpt : p ∉ t := fun h => by have := ht h; simp at this
  have hqt : q ∉ t := fun h => by have := ht h; simp at this
  have hu := hP (fun c => decide (c ∈ insert p t)) (by
    rw [rb_card_indicator, Finset.card_insert_of_notMem hpt, htc]; omega)
  have hw' := hP (fun c => decide (c ∈ insert q t)) (by
    rw [rb_card_indicator, Finset.card_insert_of_notMem hqt, htc]; omega)
  have := rb_ach_step hv hu hw'
  convert this using 1
  funext c
  simp only [Pi.add_apply, Pi.sub_apply, rbIndv, decide_eq_true_eq, Finset.mem_insert]
  by_cases hcp : c = p
  · subst hcp; simp [hpq, hpt]
  · by_cases hcq : c = q
    · subst hcq; simp [hcp, hqt]; ring
    · simp [hcp, hcq]

/-- Closure under all zero-sum integer vectors. -/
theorem rb_ach_zero_sum {P : Set (Fin n → Bool)} {a : ℕ} (ha0 : 0 < a) (han : a < n)
    (hP : ∀ r : Fin n → Bool, hw r = a → r ∈ P) :
    ∀ (m : ℕ) (z : Fin n → ℤ), ∑ c, (z c).natAbs = m → ∑ c, z c = 0 →
      ∀ v, rbAch P v → rbAch P (v + z) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro z hm hz v hv
    by_cases h0 : z = 0
    · subst h0; simpa using hv
    obtain ⟨p, hp⟩ : ∃ p, 0 < z p := by
      by_contra hneg
      push Not at hneg
      apply h0
      funext c
      have hle : ∀ c, z c ≤ 0 := hneg
      have := (Finset.sum_eq_zero_iff_of_nonpos (fun c _ => hle c)).1 hz c (Finset.mem_univ _)
      simpa using this
    obtain ⟨q, hq⟩ : ∃ q, z q < 0 := by
      by_contra hpos
      push Not at hpos
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => hpos c)).1 hz p (Finset.mem_univ _)
      omega
    have hpq : p ≠ q := by rintro rfl; omega
    let e : Fin n → ℤ := fun c => (if c = p then 1 else 0) - (if c = q then 1 else 0)
    let z' : Fin n → ℤ := z - e
    have hv' := rb_ach_move ha0 han hP hv p q hpq
    have hz' : ∑ c, z' c = 0 := by
      simp only [z', e, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hz]
      ring
    have hm' : ∑ c, (z' c).natAbs < m := by
      rw [← hm]
      have hsplit : ∀ f : Fin n → ℕ, ∑ c, f c = f p + f q +
          ∑ c ∈ (Finset.univ.erase p).erase q, f c := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hpq, Finset.mem_univ q⟩)]
        ring
      rw [hsplit, hsplit (fun c => (z c).natAbs)]
      have hrest : ∑ c ∈ (Finset.univ.erase p).erase q, (z' c).natAbs =
          ∑ c ∈ (Finset.univ.erase p).erase q, (z c).natAbs := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hcq := Finset.ne_of_mem_erase hc
        have hcp := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
        simp [z', e, hcp, hcq]
      have ep : z' p = z p - 1 := by simp [z', e, hpq]
      have eq' : z' q = z q + 1 := by simp [z', e, Ne.symm hpq]
      have hzp : (z' p).natAbs + 1 = (z p).natAbs := by rw [ep]; omega
      have hzq : (z' q).natAbs + 1 = (z q).natAbs := by rw [eq']; omega
      omega
    have := ih _ hm' z' rfl hz' _ hv'
    convert this using 1
    funext c
    simp [z', e]

/-- Every integer vector with the same total as a weight-`a` row is achievable. -/
theorem rb_ach_total {P : Set (Fin n → Bool)} {a : ℕ} (ha0 : 0 < a) (han : a < n)
    (hP : ∀ r : Fin n → Bool, hw r = a → r ∈ P) {v0 v : Fin n → ℤ} (hv0 : rbAch P v0)
    (htot : ∑ c, v c = ∑ c, v0 c) : rbAch P v := by
  have := rb_ach_zero_sum ha0 han hP _ (v - v0) rfl
    (by simp [Finset.sum_sub_distrib, htot]) v0 hv0
  simpa using this

theorem rb_alt_neg_one_sum {L : ℕ} (hL : Odd L) :
    ∑ i : Fin L, (-1 : ℤ) ^ (i : ℕ) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i)]
  obtain ⟨m, rfl⟩ := hL
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have h2 : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by rw [pow_succ, h1]; norm_num
    rw [h1, h2]; ring

end

end RobustBoolPCSP

open SymBoolPCSP.CFixing RobustBoolPCSP in
theorem solution (n : ℕ) (S : Finset ℕ) (hS : ∀ s ∈ S, s ≤ n) (a : ℕ) (ha : a ∈ S)
    (ha0 : 0 < a) (han : a < n) :
    (S = {a} → ATImage (Ham n ↑S) = {x | ∃ i j, x i ≠ x j}) ∧
    (2 ≤ S.card → ATImage (Ham n ↑S) = Set.univ) := by
  classical
  have hPa : ∀ r : Fin n → Bool, hw r = a → r ∈ Ham n ↑S := fun r hr => by
    show hw r ∈ (S : Set ℕ); rw [hr]; exact ha
  obtain ⟨r0, hr0⟩ := rb_level_exists han.le
  have hach0 : rbAch (Ham n ↑S) (rbIndv r0) := rb_ach_single (hPa r0 hr0)
  have htot0 : ∑ c, rbIndv r0 c = a := by
    simp only [rbIndv]
    rw [Finset.sum_boole]
    rw [← hr0]; rfl
  -- nonconstant targets
  have hnc : ∀ x : Fin n → Bool, (∃ i j, x i ≠ x j) → x ∈ ATImage (Ham n ↑S) := by
    rintro x ⟨i, j, hij⟩
    obtain ⟨i0, j0, hi0, hj0⟩ : ∃ i0 j0, x i0 = true ∧ x j0 = false := by
      cases hxi : x i
      · exact ⟨j, i, by cases hxj : x j <;> simp_all, hxi⟩
      · exact ⟨i, j, hxi, by cases hxj : x j <;> simp_all⟩
    set t : ℤ := ∑ c, (if x c then (1 : ℤ) else 0) with ht
    let v : Fin n → ℤ := fun c => (if x c then 1 else 0) +
      (if c = i0 then max ((a : ℤ) - t) 0 else 0) + (if c = j0 then min ((a : ℤ) - t) 0 else 0)
    have hv : rbAch (Ham n ↑S) v := by
      refine rb_ach_total ha0 han hPa hach0 ?_
      rw [htot0]
      simp only [v, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← ht]
      have := max_add_min ((a : ℤ) - t) 0
      linarith
    have hx : (fun c => decide (0 < v c)) = x := by
      funext c
      have hij0 : i0 ≠ j0 := by rintro rfl; simp_all
      cases hxc : x c
      · have hci : c ≠ i0 := by rintro rfl; simp_all
        simp only [v, hxc, if_neg hci, Bool.false_eq_true, if_false]
        have := min_le_right ((a : ℤ) - t) 0
        split_ifs <;> simp <;> omega
      · have hcj : c ≠ j0 := by rintro rfl; simp_all
        simp only [v, hxc, if_neg hcj, if_true]
        have := le_max_right ((a : ℤ) - t) 0
        split_ifs <;> simp <;> omega
    rw [← hx]
    exact rb_ach_image hv
  constructor
  · intro hSa
    subst hSa
    apply Set.Subset.antisymm _ (fun x hx => hnc x hx)
    rintro y ⟨L, hL, M, hM, rfl⟩
    by_contra hcon0
    have hcon : ∀ i j, AT L (fun l => M l i) = AT L (fun l => M l j) := by
      intro i j; by_contra h; exact hcon0 ⟨i, j, h⟩
    have hrow : ∀ l, ∑ c, (if M l c then (1 : ℤ) else 0) = a := by
      intro l
      have := hM l
      simp only [Ham, Set.mem_setOf_eq, Finset.coe_singleton, Set.mem_singleton_iff] at this
      rw [Finset.sum_boole, ← this]; rfl
    have htot : ∑ c, rbAlt M c = a := by
      simp only [rbAlt]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hrow, ← Finset.sum_mul, rb_alt_neg_one_sum hL, one_mul]
    have hn0 : 0 < n := by omega
    have hAT : ∀ c, AT L (fun l => M l c) = decide (0 < rbAlt M c) := fun c => rfl
    cases hy : AT L (fun l => M l ⟨0, hn0⟩)
    · have hall : ∀ c, rbAlt M c ≤ 0 := by
        intro c
        have := hcon c ⟨0, hn0⟩
        simp only [hy, hAT] at this
        simpa using this
      have := Finset.sum_nonpos (fun c (_ : c ∈ Finset.univ) => hall c)
      omega
    · have hall : ∀ c, 1 ≤ rbAlt M c := by
        intro c
        have := hcon c ⟨0, hn0⟩
        simp only [hy, hAT] at this
        have : 0 < rbAlt M c := by simpa using this
        omega
      have := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hall c)
      simp at this
      omega
  · intro hcard
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ S, b ≠ a := by
      by_contra hno
      push Not at hno
      have : S ⊆ {a} := fun s hs => by simp [hno s hs]
      have := Finset.card_le_card this
      simp at this; omega
    have hbn := hS b hb
    obtain ⟨rb, hrb⟩ := rb_level_exists hbn
    have hPb : rb ∈ Ham n ↑S := by show hw rb ∈ (S : Set ℕ); rw [hrb]; exact hb
    have hsum_ind : ∀ r : Fin n → Bool, ∑ c, rbIndv r c = hw r := by
      intro r; simp only [rbIndv]; rw [Finset.sum_boole]; rfl
    -- totals a ± m (a - b)
    set d : ℤ := (a : ℤ) - b with hd
    have hmoves : ∀ m : ℕ, (∃ v, rbAch (Ham n ↑S) v ∧ ∑ c, v c = a + m * d) ∧
        (∃ v, rbAch (Ham n ↑S) v ∧ ∑ c, v c = a - m * d) := by
      intro m
      induction m with
      | zero => exact ⟨⟨_, hach0, by simp [htot0]⟩, ⟨_, hach0, by simp [htot0]⟩⟩
      | succ m ih =>
        obtain ⟨⟨v1, h1, s1⟩, ⟨v2, h2, s2⟩⟩ := ih
        refine ⟨⟨_, rb_ach_step h1 (hPa r0 hr0) hPb, ?_⟩, ⟨_, rb_ach_step h2 hPb (hPa r0 hr0), ?_⟩⟩
        · simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            s1, hsum_ind, hr0, hrb, hd]
          push_cast; ring
        · simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            s2, hsum_ind, hr0, hrb, hd]
          push_cast; ring
    have hd0 : d ≠ 0 := by
      intro h; apply hba; omega
    -- totals T1 ≥ n and T0 ≤ 0 are available
    obtain ⟨T1, hT1, vT1, hvT1, sT1⟩ : ∃ T1 : ℤ, (n : ℤ) ≤ T1 ∧
        ∃ v, rbAch (Ham n ↑S) v ∧ ∑ c, v c = T1 := by
      rcases lt_or_gt_of_ne hd0 with hneg | hpos
      · obtain ⟨-, ⟨v, hv, sv⟩⟩ := hmoves n
        exact ⟨_, by nlinarith, v, hv, sv⟩
      · obtain ⟨⟨v, hv, sv⟩, -⟩ := hmoves n
        exact ⟨_, by nlinarith, v, hv, sv⟩
    obtain ⟨T0, hT0, vT0, hvT0, sT0⟩ : ∃ T0 : ℤ, T0 ≤ 0 ∧
        ∃ v, rbAch (Ham n ↑S) v ∧ ∑ c, v c = T0 := by
      rcases lt_or_gt_of_ne hd0 with hneg | hpos
      · obtain ⟨⟨v, hv, sv⟩, -⟩ := hmoves n
        exact ⟨_, by nlinarith, v, hv, sv⟩
      · obtain ⟨-, ⟨v, hv, sv⟩⟩ := hmoves n
        exact ⟨_, by nlinarith, v, hv, sv⟩
    have hn0 : 0 < n := by omega
    let c0 : Fin n := ⟨0, hn0⟩
    apply Set.eq_univ_of_forall
    intro x
    by_cases hnc' : ∃ i j, x i ≠ x j
    · exact hnc x hnc'
    push Not at hnc'
    cases hx0 : x c0
    · -- all false
      have hxf : x = fun _ => false := funext fun c => by rw [hnc' c c0, hx0]
      let v : Fin n → ℤ := fun c => if c = c0 then T0 else 0
      have hv : rbAch (Ham n ↑S) v := by
        refine rb_ach_total ha0 han hPa hvT0 ?_
        simp [v, sT0]
      have := rb_ach_image hv
      convert this using 1
      rw [hxf]; funext c
      simp only [v]; split_ifs <;> simp <;> omega
    · -- all true
      have hxt : x = fun _ => true := funext fun c => by rw [hnc' c c0, hx0]
      let v : Fin n → ℤ := fun c => if c = c0 then T1 - (n - 1) else 1
      have hv : rbAch (Ham n ↑S) v := by
        refine rb_ach_total ha0 han hPa hvT1 ?_
        rw [sT1]
        simp only [v]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0), if_pos rfl]
        rw [Finset.sum_congr rfl (fun c hc => if_neg (Finset.ne_of_mem_erase hc))]
        simp [Finset.card_erase_of_mem]
        push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
        ring
      have := rb_ach_image hv
      convert this using 1
      rw [hxt]; funext c
      simp only [v]; split_ifs <;> simp <;> omega

#print axioms solution
