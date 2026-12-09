-- Prove2me | solution 1 for FranklWang2026.three_wise_remark
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T18:28:31.770503+00:00
-- url     : https://prove2.me/submissions/1738e101-96dd-4a6e-8025-40f82cff4500

import Mathlib
import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs

namespace FranklWang2026
open Finset

section basics
variable {α : Type*} [DecidableEq α]

lemma minDeg_le (F : Finset (Finset α)) (x : α) : minDeg F ≤ deg F x :=
  ciInf_le (OrderBot.bddBelow _) x

lemma minDeg_of_isEmpty [IsEmpty α] (F : Finset (Finset α)) : minDeg F = 0 := by
  simp [minDeg]

lemma union_ne_of [Fintype α] {r : ℕ} {F : Finset (Finset α)} (h : IsRUnion r F) (hr : 1 ≤ r)
    (A : Fin r → Finset α) (hA : ∀ i, A i ∈ F) : ∃ x, ∀ i, x ∉ A i := by
  have hs := h (univ.image A) (by intro B hB; obtain ⟨i, -, rfl⟩ := mem_image.1 hB; exact hA i)
    (by exact ⟨A ⟨0, hr⟩, mem_image_of_mem _ (mem_univ _)⟩)
    (by simpa using (card_image_le (s := (univ : Finset (Fin r))) (f := A)))
  by_contra hc
  push Not at hc
  apply hs
  ext x
  simp only [mem_univ, iff_true]
  obtain ⟨i, hi⟩ := hc x
  exact (mem_sup).2 ⟨A i, mem_image_of_mem _ (mem_univ _), hi⟩

lemma walsh_eq_prod (S A : Finset α) :
    walsh S A = ∏ x ∈ S, (if x ∈ A then (-1 : ℝ) else 1) := by
  rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, walsh]

lemma sum_prod_eq [Fintype α] (h : α → ℝ) :
    ∑ S : Finset α, ∏ x ∈ S, h x = ∏ x : α, (h x + 1) := by
  rw [prod_add, ← powerset_univ]
  simp

lemma walsh_empty (A : Finset α) : walsh ∅ A = 1 := by simp [walsh]

lemma fourier_empty [Fintype α] (F : Finset (Finset α)) : fourier F ∅ = density F := by
  simp [fourier, density, walsh_empty]

end basics
end FranklWang2026
namespace FranklWang2026
open Finset

section fourier
variable {α : Type*} [DecidableEq α]

/-- Equation (3.2), for any `k ≥ 1` such that `F` is `k`-wise union. -/
lemma parity_identity [Fintype α] (F : Finset (Finset α)) (k : ℕ) (hk : 1 ≤ k)
    (h : IsRUnion k F) :
    ∑ S : Finset α, (-1 : ℝ) ^ S.card * fourier F S ^ k = 0 := by
  have key : ∀ S : Finset α, (-1 : ℝ) ^ S.card * fourier F S ^ k =
      (∑ p ∈ Fintype.piFinset (fun _ : Fin k => F),
        ∏ x ∈ S, ((-1 : ℝ) * ∏ i, (if x ∈ p i then (-1 : ℝ) else 1))) /
        ((2 : ℝ) ^ Fintype.card α) ^ k := by
    intro S
    rw [fourier, div_pow, ← Fin.prod_const k (∑ A ∈ F, walsh S A), prod_univ_sum, mul_div_assoc',
      mul_sum]
    congr 1
    refine sum_congr rfl (fun p _ => ?_)
    simp_rw [walsh_eq_prod]
    rw [prod_comm, ← prod_const, ← prod_mul_distrib]
  simp_rw [key, ← sum_div]
  rw [sum_comm]
  apply div_eq_zero_iff.2 (Or.inl _)
  apply sum_eq_zero
  intro p hp
  rw [sum_prod_eq]
  have hp' : ∀ i, p i ∈ F := fun i => Fintype.mem_piFinset.1 hp i
  obtain ⟨x, hx⟩ := union_ne_of h hk p hp'
  apply prod_eq_zero (mem_univ x)
  simp [hx]

lemma sum_walsh_mul [Fintype α] (A B : Finset α) :
    ∑ S : Finset α, walsh S A * walsh S B = if A = B then 2 ^ Fintype.card α else 0 := by
  simp_rw [walsh_eq_prod, ← prod_mul_distrib]
  rw [sum_prod_eq]
  split_ifs with hAB
  · subst hAB
    rw [← card_univ, ← prod_const]
    refine prod_congr rfl (fun x _ => ?_)
    split_ifs <;> norm_num
  · obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ A ↔ x ∈ B) := by
      by_contra hc
      push Not at hc
      exact hAB (ext hc)
    apply prod_eq_zero (mem_univ x)
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp_all

/-- Parseval's identity: `∑_S f̂(S)² = ⟨f, f⟩ = α`. -/
lemma parseval [Fintype α] (F : Finset (Finset α)) :
    ∑ S : Finset α, fourier F S ^ 2 = density F := by
  have h2 : (0 : ℝ) < 2 ^ Fintype.card α := by positivity
  simp_rw [fourier, div_pow, sq, sum_mul_sum, ← sum_div]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Finset α))) (t := F)]
  have : ∀ A ∈ F, ∑ B ∈ F, ∑ S : Finset α, walsh S A * walsh S B = 2 ^ Fintype.card α := by
    intro A hA
    simp_rw [sum_walsh_mul]
    rw [sum_ite_eq F A]
    simp [hA]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, density]
  field_simp

/-- `f̂({i}) = 2^{-n} (|F| - 2|F(i)|)`. -/
lemma fourier_singleton [Fintype α] (F : Finset (Finset α)) (i : α) :
    fourier F {i} = ((F.card : ℝ) - 2 * deg F i) / 2 ^ Fintype.card α := by
  rw [fourier, deg]
  congr 1
  have : ∀ A ∈ F, walsh {i} A = if i ∈ A then -1 else 1 := by
    intro A _
    rw [walsh_eq_prod, prod_singleton]
  rw [sum_congr rfl this, sum_ite, sum_const, sum_const,
    ← card_filter_add_card_filter_not (s := F) (fun A => i ∈ A)]
  simp only [nsmul_eq_mul, mul_neg, mul_one, Nat.cast_add]
  ring

lemma walsh_erase {S A : Finset α} {i : α} (hS : i ∈ S) (hA : i ∈ A) :
    walsh S A = - walsh S (A.erase i) := by
  rw [walsh, walsh, inter_erase, card_erase_of_mem (mem_inter.2 ⟨hS, hA⟩)]
  have : 1 ≤ (S ∩ A).card := card_pos.2 ⟨i, mem_inter.2 ⟨hS, hA⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le this
  rw [hm, Nat.add_sub_cancel_left, pow_add]
  ring

/-- **Fact 3.3**: for a downset `F` and `i ∈ S`, `|f̂(S)| ≤ f̂({i})`. -/
lemma fact_3_3 [Fintype α] (F : Finset (Finset α)) (hF : IsDownset F) (S : Finset α) (i : α)
    (hi : i ∈ S) : |fourier F S| ≤ fourier F {i} := by
  set F1 := F.filter (fun A => i ∈ A)
  set F0 := F.filter (fun A => i ∉ A)
  have hinj : Set.InjOn (fun A : Finset α => A.erase i) F1 := by
    intro A hA B hB hAB
    have hA' := (mem_filter.1 hA).2
    have hB' := (mem_filter.1 hB).2
    simp only at hAB
    rw [← insert_erase hA', ← insert_erase hB', hAB]
  have hsub : F1.image (fun A => A.erase i) ⊆ F0 := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    exact mem_filter.2 ⟨hF A (mem_filter.1 hA).1 _ (erase_subset _ _), notMem_erase _ _⟩
  have hsum : ∑ A ∈ F, walsh S A = ∑ A ∈ F0 \ F1.image (fun A => A.erase i), walsh S A := by
    rw [← sum_filter_add_sum_filter_not F (fun A => i ∈ A)]
    have e1 : ∑ A ∈ F1, walsh S A = - ∑ B ∈ F1.image (fun A => A.erase i), walsh S B := by
      rw [sum_image hinj, ← sum_neg_distrib]
      exact sum_congr rfl (fun A hA => walsh_erase hi (mem_filter.1 hA).2)
    rw [e1, ← sum_sdiff hsub]
    ring
  have hcard : (F1.image (fun A => A.erase i)).card = F1.card := card_image_of_injOn hinj
  have h2 : (0 : ℝ) < 2 ^ Fintype.card α := by positivity
  rw [fourier_singleton, fourier, abs_div, abs_of_pos h2, hsum]
  apply div_le_div_of_nonneg_right _ h2.le
  calc |∑ A ∈ F0 \ F1.image (fun A => A.erase i), walsh S A|
      ≤ ∑ A ∈ F0 \ F1.image (fun A => A.erase i), |walsh S A| := abs_sum_le_sum_abs _ _
    _ = ((F0 \ F1.image (fun A => A.erase i)).card : ℝ) := by
        simp [walsh]
    _ = (F.card : ℝ) - 2 * deg F i := by
        rw [card_sdiff_of_subset hsub, hcard, Nat.cast_sub (by rw [← hcard]; exact card_le_card hsub)]
        have := card_filter_add_card_filter_not (s := F) (fun A => i ∈ A)
        rw [deg]
        have h' : (F0.card : ℝ) = F.card - F1.card := by
          rw [← this]; push_cast; ring
        rw [h']; ring

end fourier
end FranklWang2026
namespace FranklWang2026
open Finset

section lemma31
variable {α : Type*} [DecidableEq α]

lemma isRUnion_mono [Fintype α] {r r' : ℕ} {F : Finset (Finset α)} (hr : r ≤ r') (h : IsRUnion r' F) :
    IsRUnion r F := fun s hs hne hc => h s hs hne (hc.trans hr)

lemma univ_notMem [Fintype α] {r : ℕ} {F : Finset (Finset α)} (h : IsRUnion r F) (hr : 1 ≤ r) :
    (univ : Finset α) ∉ F := by
  intro hu
  exact h {univ} (by simpa using hu) (by simp) (by simpa using hr) (by simp)

omit [DecidableEq α] in
lemma density_nonneg [Fintype α] (F : Finset (Finset α)) : 0 ≤ density F := by
  unfold density; positivity

lemma density_lt_one [Fintype α] {r : ℕ} {F : Finset (Finset α)} (h : IsRUnion r F)
    (hr : 1 ≤ r) : density F < 1 := by
  have hsub : F ⊆ (univ : Finset (Finset α)).erase univ :=
    fun A hA => mem_erase.2 ⟨fun h' => univ_notMem h hr (h' ▸ hA), mem_univ _⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset] at hc
  have h1 : 1 ≤ 2 ^ Fintype.card α := Nat.one_le_two_pow
  unfold density
  rw [div_lt_one (by positivity)]
  have : (F.card : ℝ) ≤ (2 ^ Fintype.card α : ℕ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub h1]; exact_mod_cast hc
  push_cast at this
  linarith

/-- `1` on sets of odd size, `0` on sets of even size. -/
noncomputable def oddW (S : Finset α) : ℝ := (1 - (-1 : ℝ) ^ S.card) / 2

omit [DecidableEq α] in
lemma odd_weight (S : Finset α) : oddW S = 0 ∨ (oddW S = 1 ∧ S.Nonempty) := by
  unfold oddW
  rcases neg_one_pow_eq_or ℝ S.card with h | h
  · left; rw [h]; norm_num
  · right
    refine ⟨by rw [h]; norm_num, ?_⟩
    rw [nonempty_iff_ne_empty]
    rintro rfl
    norm_num at h

/-- The maximal singleton coefficient bounds every nonempty coefficient (by Fact 3.3). -/
lemma exists_max_singleton [Fintype α] [Nonempty α] (F : Finset (Finset α)) (hF : IsDownset F) :
    ∃ i0 : α, ∀ S : Finset α, S.Nonempty → |fourier F S| ≤ fourier F {i0} := by
  obtain ⟨i0, -, hi0⟩ := exists_max_image (univ : Finset α) (fun i => fourier F {i}) univ_nonempty
  refine ⟨i0, fun S hS => ?_⟩
  obtain ⟨i, hi⟩ := hS
  exact (fact_3_3 F hF S i hi).trans (hi0 i (mem_univ _))

lemma two_pow_sub (n : ℕ) (k : ℕ) :
    (2 : ℝ) ^ ((n : ℤ) - k) = 2 ^ n / 2 ^ k := by
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]

lemma minDeg_eq_zero_of_empty [Fintype α] (F : Finset (Finset α)) (hF : F = ∅) :
    minDeg F = 0 := by
  rcases isEmpty_or_nonempty α with hα | hne
  · exact minDeg_of_isEmpty F
  · obtain ⟨x⟩ := hne
    exact Nat.eq_zero_of_le_zero ((minDeg_le F x).trans (by simp [deg, hF]))

/-- **Lemma 3.1**: a `4`-wise union downset has `δ(F) ≤ (|F|/2) (1 - √(|F| / 2^{n-1}))`. -/
theorem lemma_3_1 [Fintype α] (F : Finset (Finset α)) (h4 : IsRUnion 4 F) (hd : IsDownset F) :
    (minDeg F : ℝ) ≤
      (F.card : ℝ) / 2 * (1 - Real.sqrt (F.card / 2 ^ ((Fintype.card α : ℤ) - 1))) := by
  set n := Fintype.card α
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hsq : Real.sqrt (F.card / 2 ^ ((n : ℤ) - 1)) = Real.sqrt (2 * density F) := by
    congr 1
    rw [show ((n : ℤ) - 1) = (n : ℤ) - ((1 : ℕ) : ℤ) by norm_num, two_pow_sub n 1, density]
    field_simp
    rfl
  rw [hsq]
  rcases F.eq_empty_or_nonempty with hF | hF
  · rw [minDeg_eq_zero_of_empty F hF, hF]; simp
  have hne : Nonempty α := by
    by_contra hα
    rw [not_nonempty_iff] at hα
    obtain ⟨A, hA⟩ := hF
    exact univ_notMem h4 (by norm_num) (by rwa [Subsingleton.elim A univ] at hA)
  set a := density F with ha
  have ha0 : 0 < a := by
    rw [ha, density]; exact div_pos (by exact_mod_cast hF.card_pos) hN
  obtain ⟨i0, hi0⟩ := exists_max_singleton F hd
  set m := fourier F {i0} with hm
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hi0 {i0} (singleton_nonempty _))
  -- the identities
  have p2 := parity_identity F 2 (by norm_num) (isRUnion_mono (by norm_num) h4)
  have p4 := parity_identity F 4 (by norm_num) h4
  have pars := parseval F
  have hO2 : ∑ S : Finset α, oddW S * fourier F S ^ 2 = a / 2 := by
    have : ∑ S : Finset α, oddW S * fourier F S ^ 2 =
        (∑ S : Finset α, fourier F S ^ 2 - ∑ S : Finset α, (-1 : ℝ) ^ S.card * fourier F S ^ 2) / 2 := by
      rw [← sum_sub_distrib, sum_div]; refine sum_congr rfl (fun S _ => ?_); simp only [oddW]; ring
    rw [this, pars, p2]; ring
  have hE4 : ∑ S : Finset α, (1 - oddW S) * fourier F S ^ 4 = ∑ S : Finset α, oddW S * fourier F S ^ 4 := by
    rw [← sub_eq_zero, ← sum_sub_distrib, ← p4]
    refine sum_congr rfl (fun S _ => ?_); simp only [oddW]; ring
  have hlow : a ^ 4 ≤ ∑ S : Finset α, (1 - oddW S) * fourier F S ^ 4 := by
    have hnn : ∀ S ∈ (univ : Finset (Finset α)), 0 ≤ (1 - oddW S) * fourier F S ^ 4 := by
      intro S _
      rcases odd_weight S with h | ⟨h, -⟩ <;> rw [h] <;> positivity
    have := single_le_sum hnn (mem_univ (∅ : Finset α))
    have h0 : oddW (∅ : Finset α) = 0 := by simp [oddW]
    simpa [h0, fourier_empty, ← ha] using this
  have hup : ∑ S : Finset α, oddW S * fourier F S ^ 4 ≤ ∑ S : Finset α, m ^ 2 * (oddW S * fourier F S ^ 2) := by
    refine sum_le_sum (fun S _ => ?_)
    rcases odd_weight S with h | ⟨h, hS⟩
    · rw [h]; simp
    · rw [h]
      have hb := hi0 S hS
      have : fourier F S ^ 2 ≤ m ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      nlinarith [sq_nonneg (fourier F S)]
  rw [← mul_sum, hO2] at hup
  have key : 2 * a ^ 3 ≤ m ^ 2 := by
    have : a ^ 4 ≤ m ^ 2 * (a / 2) := by linarith
    nlinarith [pow_pos ha0 3]
  have hsqrt : a * Real.sqrt (2 * a) ≤ m := by
    have e : a * Real.sqrt (2 * a) = Real.sqrt (2 * a ^ 3) := by
      rw [show 2 * a ^ 3 = a ^ 2 * (2 * a) by ring, Real.sqrt_mul (sq_nonneg a) (2 * a),
        Real.sqrt_sq ha0.le]
    rw [e]; exact Real.sqrt_le_iff.2 ⟨hm0, key⟩
  have hmform : m = ((F.card : ℝ) - 2 * deg F i0) / 2 ^ n := fourier_singleton F i0
  have hcard : (F.card : ℝ) = a * 2 ^ n := by rw [ha, density]; field_simp; rfl
  have hdeg : (deg F i0 : ℝ) ≤ (F.card : ℝ) / 2 * (1 - Real.sqrt (2 * a)) := by
    rw [hmform, le_div_iff₀ hN] at hsqrt
    rw [hcard] at hsqrt ⊢
    nlinarith
  exact (Nat.cast_le.2 (minDeg_le F i0)).trans hdeg

/-- **Concluding remark (Section 4)**: for a `3`-wise union downset,
`δ(F)/2^n ≤ α(1 - 2α)/(2(1 - α))`, hence `δ(F)/2^n ≤ 63/736` when `α ≤ 9/32`. -/
theorem three_wise_remark_arch [Fintype α] (F : Finset (Finset α)) (h3 : IsRUnion 3 F)
    (hd : IsDownset F) :
    (minDeg F : ℝ) / 2 ^ Fintype.card α ≤
        density F * (1 - 2 * density F) / (2 * (1 - density F)) ∧
      (density F ≤ 9 / 32 → (minDeg F : ℝ) / 2 ^ Fintype.card α ≤ 63 / 736) := by
  set n := Fintype.card α
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  set a := density F with ha
  have ha1 : a < 1 := density_lt_one h3 (by norm_num)
  have ha0 : 0 ≤ a := density_nonneg F
  have main : (minDeg F : ℝ) / 2 ^ n ≤ a * (1 - 2 * a) / (2 * (1 - a)) := by
    rcases F.eq_empty_or_nonempty with hF | hF
    · rw [minDeg_eq_zero_of_empty F hF, ha, density, hF]; simp
    have hne : Nonempty α := by
      by_contra hα
      rw [not_nonempty_iff] at hα
      obtain ⟨A, hA⟩ := hF
      exact univ_notMem h3 (by norm_num) (by rwa [Subsingleton.elim A univ] at hA)
    have ha0' : 0 < a := by
      rw [ha, density]; exact div_pos (by exact_mod_cast hF.card_pos) hN
    obtain ⟨i0, hi0⟩ := exists_max_singleton F hd
    set m := fourier F {i0} with hm
    have p3 := parity_identity F 3 (by norm_num) h3
    have pars := parseval F
    rw [← add_sum_erase _ _ (mem_univ (∅ : Finset α))] at p3 pars
    simp only [card_empty, pow_zero, one_mul, fourier_empty, ← ha] at p3 pars
    have hcube : a ^ 3 ≤ ∑ S ∈ univ.erase (∅ : Finset α), m * fourier F S ^ 2 := by
      have : a ^ 3 = - ∑ S ∈ univ.erase (∅ : Finset α), (-1 : ℝ) ^ S.card * fourier F S ^ 3 := by
        linarith
      rw [this, ← sum_neg_distrib]
      refine sum_le_sum (fun S hS => ?_)
      have hSne : S.Nonempty := nonempty_iff_ne_empty.2 (ne_of_mem_erase hS)
      have hb := hi0 S hSne
      have h1 : -((-1 : ℝ) ^ S.card * fourier F S ^ 3) ≤ |fourier F S| ^ 3 := by
        rcases neg_one_pow_eq_or ℝ S.card with h | h <;> rw [h]
        · have : -(fourier F S ^ 3) ≤ |fourier F S| ^ 3 := by
            rw [← abs_pow]; exact neg_le_abs _
          linarith
        · have : fourier F S ^ 3 ≤ |fourier F S| ^ 3 := by rw [← abs_pow]; exact le_abs_self _
          linarith
      have h2 : |fourier F S| ^ 3 ≤ m * fourier F S ^ 2 := by
        calc |fourier F S| ^ 3 = |fourier F S| * fourier F S ^ 2 := by
              rw [pow_succ', sq_abs]
          _ ≤ m * fourier F S ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      linarith
    rw [← mul_sum] at hcube
    have hrest : ∑ S ∈ univ.erase (∅ : Finset α), fourier F S ^ 2 = a - a ^ 2 := by linarith
    rw [hrest] at hcube
    have hmform : m = a - 2 * (deg F i0 : ℝ) / 2 ^ n := by
      rw [hm, fourier_singleton, ha, density]; ring
    have hd0 : (minDeg F : ℝ) ≤ deg F i0 := Nat.cast_le.2 (minDeg_le F i0)
    have h1a : 0 < 1 - a := by linarith
    rw [div_le_div_iff₀ hN (by positivity)]
    have hm' : a ^ 2 ≤ m * (1 - a) := by
      have : a * a ^ 2 ≤ a * (m * (1 - a)) := by nlinarith
      exact le_of_mul_le_mul_left this ha0'
    rw [hmform] at hm'
    have : (deg F i0 : ℝ) / 2 ^ n * 2 * (1 - a) ≤ a * (1 - 2 * a) := by
      have e : 2 * (deg F i0 : ℝ) / 2 ^ n = (deg F i0 : ℝ) / 2 ^ n * 2 := by ring
      rw [e] at hm'; nlinarith
    have hdd : (minDeg F : ℝ) / 2 ^ n ≤ (deg F i0 : ℝ) / 2 ^ n :=
      div_le_div_of_nonneg_right hd0 hN.le
    have := mul_le_mul_of_nonneg_right hdd (by linarith : (0 : ℝ) ≤ 2 * (1 - a))
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at this
    calc (minDeg F : ℝ) * (2 * (1 - a)) = (minDeg F : ℝ) / 2 ^ n * (2 * (1 - a)) * 2 ^ n := by
          field_simp
      _ ≤ a * (1 - 2 * a) * 2 ^ n := by
          apply mul_le_mul_of_nonneg_right _ hN.le
          calc (minDeg F : ℝ) / 2 ^ n * (2 * (1 - a)) ≤ (deg F i0 : ℝ) / 2 ^ n * (2 * (1 - a)) :=
                mul_le_mul_of_nonneg_right hdd (by linarith)
            _ ≤ a * (1 - 2 * a) := by linarith
  refine ⟨main, fun h932 => main.trans ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith [mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ 9 / 32 - a)]

end lemma31
end FranklWang2026
namespace FranklWang2026
open Finset

section fcase
variable {α : Type*} [DecidableEq α]

lemma g_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2 / 3) :
    u ^ 2 * (1 - u) ≤ v ^ 2 * (1 - v) := by
  nlinarith [mul_nonneg (sub_nonneg.2 huv) (mul_nonneg hu (sub_nonneg.2 huv)),
    mul_nonneg (sub_nonneg.2 huv) (mul_nonneg (by linarith : (0 : ℝ) ≤ v) (by linarith : (0 : ℝ) ≤ 2 / 3 - v)),
    mul_nonneg (sub_nonneg.2 huv) (mul_nonneg hu (by linarith : (0 : ℝ) ≤ 2 / 3 - v))]

/-- **The last step of the proof of Theorem 1.5**: a `4`-wise union downset with
`|F| ≤ 7 · 2^{n-6}` (the conclusion of Theorem 1.3(ii)) has `δ(F) < 0.932 · 2^{n-5}`. -/
theorem fourier_case [Fintype α] (F : Finset (Finset α)) (h4 : IsRUnion 4 F) (hd : IsDownset F)
    (hcard : (F.card : ℝ) ≤ 7 * (2 : ℝ) ^ ((Fintype.card α : ℤ) - 6)) :
    (minDeg F : ℝ) < 0.932 * (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) := by
  have h31 := lemma_3_1 F h4 hd
  generalize hn : Fintype.card α = n at h31 hcard ⊢
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  rw [show ((n : ℤ) - 6) = (n : ℤ) - ((6 : ℕ) : ℤ) by norm_num, two_pow_sub] at hcard
  rw [show ((n : ℤ) - 5) = (n : ℤ) - ((5 : ℕ) : ℤ) by norm_num, two_pow_sub]
  rw [show ((n : ℤ) - 1) = (n : ℤ) - ((1 : ℕ) : ℤ) by norm_num, two_pow_sub] at h31
  obtain ⟨a, hF⟩ : ∃ a : ℝ, (F.card : ℝ) = a * 2 ^ n := ⟨F.card / 2 ^ n, by field_simp⟩
  rw [hF] at hcard h31
  have ha0 : 0 ≤ a := by
    by_contra hc; push Not at hc
    have : a * 2 ^ n < 0 := mul_neg_of_neg_of_pos hc hN
    have : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
    linarith
  have ha1 : a ≤ 7 / 64 := by
    have : a * 2 ^ n ≤ 7 / 64 * 2 ^ n := by linarith
    exact le_of_mul_le_mul_right this hN
  have hs : a * 2 ^ n / (2 ^ n / 2 ^ 1) = 2 * a := by field_simp
  rw [hs] at h31
  set u := Real.sqrt (2 * a) with hu
  set v := Real.sqrt (7 / 32) with hv
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = 7 / 32 := Real.sq_sqrt (by norm_num)
  have huv : u ≤ v := Real.sqrt_le_sqrt (by linarith)
  have hv23 : v ≤ 2 / 3 := by
    rw [hv, Real.sqrt_le_left (by norm_num)]; norm_num
  have hvlow : 0.4675 < v := by
    rw [hv]; exact Real.lt_sqrt (by norm_num) |>.2 (by norm_num)
  have hg := g_mono hu0 huv hv23
  -- minDeg ≤ |F|/2 (1 - u) = 2^n/4 · u² (1 - u)
  have e : a * 2 ^ n / 2 * (1 - u) = 2 ^ n / 4 * (u ^ 2 * (1 - u)) := by
    rw [hu2]; ring
  rw [e] at h31
  calc (minDeg F : ℝ) ≤ 2 ^ n / 4 * (u ^ 2 * (1 - u)) := h31
    _ ≤ 2 ^ n / 4 * (v ^ 2 * (1 - v)) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ < 0.932 * (2 ^ n / 2 ^ 5) := by
        rw [hv2]; norm_num
        nlinarith

end fcase
end FranklWang2026
namespace FranklWang2026
open Finset

section bd
variable {α : Type*} [DecidableEq α]

lemma bd_union [Fintype α] (Z : Finset α) (r : ℕ) (hZ : Z.card = r + 1) :
    IsRUnion r (braceDaykin Z) := by
  intro s hs _ hcard hsup
  have h1 : (s.sup id ∩ Z) = s.biUnion (fun B => B ∩ Z) := by
    ext x; simp only [mem_inter, mem_sup, id, mem_biUnion]; tauto
  have h2 : (s.biUnion (fun B => B ∩ Z)).card ≤ s.card := by
    refine (card_biUnion_le).trans ?_
    calc ∑ B ∈ s, (B ∩ Z).card ≤ ∑ _B ∈ s, 1 :=
          sum_le_sum (fun B hB => (mem_filter.1 (hs hB)).2)
      _ = s.card := by simp
  rw [hsup, univ_inter] at h1
  rw [← h1] at h2
  omega

lemma bd_decomp {Z B : Finset α} : B = (B ∩ Z) ∪ (B \ Z) := by
  ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto

lemma bd_card [Fintype α] (Z : Finset α) (r : ℕ) (hZ : Z.card = r + 1) :
    (braceDaykin Z).card = (r + 2) * 2 ^ (Fintype.card α - (r + 1)) := by
  set T := Z.powerset.filter (fun T => T.card ≤ 1)
  set P := (univ \ Z).powerset
  have hT : T.card = r + 2 := by
    have : T = Z.powersetCard 0 ∪ Z.powersetCard 1 := by
      ext U; simp only [T, mem_filter, mem_powerset, mem_union, mem_powersetCard]
      by_cases h : U ⊆ Z <;> simp only [h, true_and, false_and, or_self]; omega
    rw [this, card_union_of_disjoint, card_powersetCard, card_powersetCard, hZ]
    · simp; ring
    · rw [disjoint_left]; intro U h1 h2
      rw [mem_powersetCard] at h1 h2; omega
  have hP : P.card = 2 ^ (Fintype.card α - (r + 1)) := by
    rw [card_powerset, card_sdiff_of_subset (subset_univ _), card_univ, hZ]
  have himg : braceDaykin Z = (T ×ˢ P).image (fun p => p.1 ∪ p.2) := by
    ext B
    simp only [braceDaykin, mem_filter, mem_univ, true_and, mem_image, mem_product, T, P,
      mem_powerset, Prod.exists]
    constructor
    · intro hB
      exact ⟨B ∩ Z, B \ Z, ⟨⟨inter_subset_right, hB⟩, fun x hx => by
        simp only [mem_sdiff, mem_univ, true_and] at hx ⊢; exact hx.2⟩, bd_decomp.symm⟩
    · rintro ⟨U, C, ⟨⟨hU, hU1⟩, hC⟩, rfl⟩
      have : (U ∪ C) ∩ Z = U := by
        ext x; simp only [mem_union, mem_inter]
        constructor
        · rintro ⟨hx | hx, hz⟩
          · exact hx
          · exact absurd hz (by have := hC hx; simp at this; exact this)
        · intro hx; exact ⟨Or.inl hx, hU hx⟩
      rw [this]; exact hU1
  have hinj : Set.InjOn (fun p : Finset α × Finset α => p.1 ∪ p.2) (T ×ˢ P : Finset _) := by
    rintro ⟨U, C⟩ h ⟨U', C'⟩ h' heq
    simp only [coe_product, Set.mem_prod, mem_coe, T, P, mem_filter, mem_powerset] at h h'
    simp only at heq
    have hUZ : ∀ {U C : Finset α}, U ⊆ Z → C ⊆ univ \ Z → (U ∪ C) ∩ Z = U ∧ (U ∪ C) \ Z = C := by
      intro U C hU hC
      constructor
      · ext x; simp only [mem_union, mem_inter]
        constructor
        · rintro ⟨hx | hx, hz⟩
          · exact hx
          · exact absurd hz (by have := hC hx; simp at this; exact this)
        · intro hx; exact ⟨Or.inl hx, hU hx⟩
      · ext x; simp only [mem_union, mem_sdiff]
        constructor
        · rintro ⟨hx | hx, hz⟩
          · exact absurd (hU hx) hz
          · exact hx
        · intro hx; exact ⟨Or.inr hx, by have := hC hx; simp at this; exact this⟩
    obtain ⟨a1, a2⟩ := hUZ h.1.1 h.2
    obtain ⟨b1, b2⟩ := hUZ h'.1.1 h'.2
    rw [heq] at a1 a2
    rw [Prod.mk.injEq]; exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩
  rw [himg, card_image_of_injOn hinj, card_product, hT, hP]

/-- The members of `B_Z` through `z ∈ Z` are exactly `{z} ∪ C`, `C ⊆ X \ Z`. -/
lemma bd_deg_mem [Fintype α] (Z : Finset α) (z : α) (hz : z ∈ Z) :
    deg (braceDaykin Z) z = 2 ^ (Fintype.card α - Z.card) := by
  have himg : (braceDaykin Z).filter (fun B => z ∈ B) = (univ \ Z).powerset.image (insert z) := by
    ext B
    simp only [braceDaykin, mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · rintro ⟨hB1, hzB⟩
      refine ⟨B.erase z, fun x hx => ?_, insert_erase hzB⟩
      simp only [mem_sdiff, mem_univ, true_and]
      intro hxZ
      have hx' := mem_erase.1 hx
      have : ({z, x} : Finset α) ⊆ B ∩ Z := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_inter.2 ⟨hzB, hz⟩
        · exact mem_inter.2 ⟨hx'.2, hxZ⟩
      have := card_le_card this
      rw [card_pair (Ne.symm hx'.1)] at this
      omega
    · rintro ⟨C, hC, rfl⟩
      refine ⟨?_, mem_insert_self _ _⟩
      have : insert z C ∩ Z ⊆ {z} := by
        intro y hy
        simp only [mem_inter, mem_insert] at hy
        rcases hy with ⟨rfl | hyC, hyZ⟩
        · exact mem_singleton_self _
        · have := hC hyC; simp at this; exact absurd hyZ this
      exact (card_le_card this).trans (by simp)
  have hinj : Set.InjOn (insert z) ((univ \ Z).powerset : Set (Finset α)) := by
    intro C hC C' hC' h
    rw [mem_coe, mem_powerset] at hC hC'
    have hzC : z ∉ C := fun h' => by have := hC h'; simp at this; exact this hz
    have hzC' : z ∉ C' := fun h' => by have := hC' h'; simp at this; exact this hz
    rw [← erase_insert hzC, ← erase_insert hzC', h]
  rw [deg, himg, card_image_of_injOn hinj, card_powerset, card_sdiff_of_subset (subset_univ _),
    card_univ]

lemma bd_deg_ge [Fintype α] (Z : Finset α) (z x : α) (hz : z ∈ Z) :
    2 ^ (Fintype.card α - Z.card) ≤ deg (braceDaykin Z) x := by
  by_cases hx : x ∈ Z
  · rw [bd_deg_mem Z x hx]
  rw [← bd_deg_mem Z z hz]
  -- inject `{B ∈ B_Z : z ∈ B}` into `{B ∈ B_Z : x ∈ B}`
  let f : Finset α → Finset α := fun B => if x ∈ B then B else insert x (B.erase z)
  apply card_le_card_of_injOn f
  · intro B hB
    simp only [coe_filter, braceDaykin, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hB ⊢
    simp only [f]
    split_ifs with hxB
    · exact ⟨hB.1, hxB⟩
    · refine ⟨?_, mem_insert_self _ _⟩
      have : insert x (B.erase z) ∩ Z ⊆ (B ∩ Z).erase z := by
        intro y hy
        simp only [mem_inter, mem_insert, mem_erase] at hy ⊢
        rcases hy with ⟨rfl | ⟨hyz, hyB⟩, hyZ⟩
        · exact absurd hyZ hx
        · exact ⟨hyz, hyB, hyZ⟩
      exact (card_le_card this).trans ((card_erase_le).trans hB.1)
  · intro B hB B' hB' h
    simp only [coe_filter, braceDaykin, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hB hB'
    simp only [f] at h
    have hxz : x ≠ z := fun h' => hx (h' ▸ hz)
    split_ifs at h with h1 h2 h2
    · exact h
    · -- B contains x and z; image of B' lacks z
      exfalso
      have : z ∈ insert x (B'.erase z) := h ▸ hB.2
      simp [hxz.symm] at this
    · exfalso
      have : z ∈ insert x (B.erase z) := h ▸ hB'.2
      simp [hxz.symm] at this
    · have e1 : B = insert z ((insert x (B.erase z)).erase x) := by
        rw [erase_insert (by simp [h1]), insert_erase hB.2]
      have e2 : B' = insert z ((insert x (B'.erase z)).erase x) := by
        rw [erase_insert (by simp [h2]), insert_erase hB'.2]
      rw [e1, e2, h]

/-- **Example 1.2** (Brace and Daykin): for `|Z| = r + 1`, `B_Z` is `r`-wise union, has
`(r + 2) 2^{n-r-1}` members and minimum degree `2^{n-r-1}`. -/
theorem brace_daykin [Fintype α] (Z : Finset α) (r : ℕ) (hZ : Z.card = r + 1) :
    IsRUnion r (braceDaykin Z) ∧
      (braceDaykin Z).card = (r + 2) * 2 ^ (Fintype.card α - (r + 1)) ∧
      minDeg (braceDaykin Z) = 2 ^ (Fintype.card α - (r + 1)) := by
  refine ⟨bd_union Z r hZ, bd_card Z r hZ, ?_⟩
  obtain ⟨z, hz⟩ : Z.Nonempty := card_pos.1 (by omega)
  apply le_antisymm
  · rw [← hZ, ← bd_deg_mem Z z hz]; exact minDeg_le _ z
  · have : Nonempty α := ⟨z⟩
    rw [← hZ]
    exact le_ciInf (fun x => bd_deg_ge Z z x hz)

/-- **Theorem 1.5, sharpness**: for every `n ≥ 5` some `4`-wise union family has
`δ(F) = 2^{n-5}`. -/
theorem daykin_four_sharp [Fintype α] (hn : 5 ≤ Fintype.card α) :
    ∃ F : Finset (Finset α), IsRUnion 4 F ∧ minDeg F = 2 ^ (Fintype.card α - 5) := by
  obtain ⟨Z, -, hZ⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := 5)
    (by rw [card_univ]; exact hn)
  obtain ⟨h1, -, h3⟩ := brace_daykin Z 4 hZ
  exact ⟨_, h1, h3⟩

end bd
end FranklWang2026
namespace FranklWang2026
open Finset

section cross
variable {α : Type*} [DecidableEq α]

/-- **Observation 2.6**: cross-union families on `X` satisfy `|G| + |H| ≤ 2^{|X|}`; in the case of
equality (and `G, H ≠ ∅`) some `G ∈ G`, `H ∈ H` have `|G ∪ H| = |X| - 1`. -/
theorem cross_union_bound (X : Finset α) (G H : Finset (Finset α)) (hG : ∀ A ∈ G, A ⊆ X)
    (hH : ∀ B ∈ H, B ⊆ X) (hc : IsCrossUnionOn X G H) :
    G.card + H.card ≤ 2 ^ X.card ∧
      (G.Nonempty → H.Nonempty → G.card + H.card = 2 ^ X.card →
        ∃ A ∈ G, ∃ B ∈ H, (A ∪ B).card + 1 = X.card) := by
  set Hc := H.image (fun B => X \ B)
  have hinj : Set.InjOn (fun B => X \ B) (H : Set (Finset α)) := by
    intro B hB B' hB' h
    simp only at h
    rw [← Finset.sdiff_sdiff_eq_self (hH B hB), h, Finset.sdiff_sdiff_eq_self (hH B' hB')]
  have hHc : Hc.card = H.card := card_image_of_injOn hinj
  have hdisj : Disjoint G Hc := by
    rw [disjoint_left]
    intro A hA hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hA'
    exact hc _ hA B hB (by rw [sdiff_union_self_eq_union, union_eq_left.2 (hH B hB)])
  have hsub : G ∪ Hc ⊆ X.powerset := by
    intro A hA
    rcases mem_union.1 hA with h | h
    · exact mem_powerset.2 (hG A h)
    · obtain ⟨B, -, rfl⟩ := mem_image.1 h; exact mem_powerset.2 sdiff_subset
  have hle : G.card + H.card ≤ 2 ^ X.card := by
    rw [← hHc, ← card_union_of_disjoint hdisj, ← card_powerset]; exact card_le_card hsub
  refine ⟨hle, fun hGne hHne heq => ?_⟩
  have hall : G ∪ Hc = X.powerset :=
    eq_of_subset_of_card_le hsub (by rw [card_powerset, card_union_of_disjoint hdisj, hHc, heq])
  obtain ⟨A, hA, hmax⟩ := exists_max_image G card hGne
  have hAX := hG A hA
  have hAne : A ≠ X := by
    rintro rfl
    obtain ⟨B, hB⟩ := hHne
    exact hc _ hA B hB (union_eq_left.2 (hH B hB))
  obtain ⟨y, hyX, hyA⟩ : ∃ y ∈ X, y ∉ A := by
    by_contra h; push Not at h; exact hAne (Subset.antisymm hAX h)
  have hmem : insert y A ∈ G ∪ Hc := by
    rw [hall]; exact mem_powerset.2 (insert_subset hyX hAX)
  have hnotG : insert y A ∉ G := by
    intro h
    have := hmax _ h
    rw [card_insert_of_notMem hyA] at this; omega
  obtain ⟨B, hB, hBe⟩ := mem_image.1 ((mem_union.1 hmem).resolve_left hnotG)
  refine ⟨A, hA, B, hB, ?_⟩
  have hBX := hH B hB
  have : A ∪ B = X.erase y := by
    ext x
    simp only [mem_union, mem_erase]
    constructor
    · rintro (hx | hx)
      · exact ⟨fun h => hyA (h ▸ hx), hAX hx⟩
      · refine ⟨fun h => ?_, hBX hx⟩
        have : y ∈ X \ B := by rw [hBe]; exact mem_insert_self _ _
        exact (mem_sdiff.1 this).2 (h ▸ hx)
    · rintro ⟨hxy, hxX⟩
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · right
        by_contra hxB
        have : x ∈ X \ B := mem_sdiff.2 ⟨hxX, hxB⟩
        rw [hBe, mem_insert] at this
        rcases this with h | h
        · exact hxy h
        · exact hxA h
  rw [this, card_erase_of_mem hyX]
  have : 0 < X.card := card_pos.2 ⟨y, hyX⟩
  omega

/-- **(2.3)**: cross-union families on `X` satisfy `|G| |H| ≤ 2^{2|X|} / 4`. -/
theorem cross_union_prod (X : Finset α) (G H : Finset (Finset α)) (hG : ∀ A ∈ G, A ⊆ X)
    (hH : ∀ B ∈ H, B ⊆ X) (hc : IsCrossUnionOn X G H) :
    (G.card : ℝ) * H.card ≤ (2 : ℝ) ^ (2 * X.card) / 4 := by
  have h := (cross_union_bound X G H hG hH hc).1
  have h' : (G.card : ℝ) + H.card ≤ 2 ^ X.card := by exact_mod_cast h
  have hx : (0 : ℝ) ≤ G.card + H.card := by positivity
  rw [pow_mul', le_div_iff₀ (by norm_num)]
  nlinarith [sq_nonneg ((G.card : ℝ) - H.card), mul_le_mul h' h' hx (by positivity)]

/-- **(1.1)**: if every member of `F` lies inside `Y₁ ∪ ⋯ ∪ Y_ℓ` then
`|F| ≤ ∏ᵢ |F|_{Yᵢ}|` (stated without needing the `Yᵢ` to be disjoint). -/
theorem trace_product {ℓ : ℕ} (Y : Fin ℓ → Finset α) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A ⊆ univ.sup Y) :
    F.card ≤ ∏ i, (trace F (Y i)).card := by
  rw [← Fintype.card_piFinset]
  apply card_le_card_of_injOn (fun A i => A ∩ Y i)
  · intro A hA
    rw [mem_coe, Fintype.mem_piFinset]
    intro i; exact mem_image_of_mem _ hA
  · intro A hA B hB h
    have key : ∀ C ∈ F, C = univ.sup (fun i => C ∩ Y i) := by
      intro C hC
      ext x
      simp only [mem_sup, mem_univ, true_and, mem_inter]
      constructor
      · intro hx
        obtain ⟨i, -, hi⟩ := mem_sup.1 (hF C hC hx)
        exact ⟨i, hx, hi⟩
      · rintro ⟨i, hx, -⟩; exact hx
    rw [key A hA, key B hB]
    simp only at h
    rw [h]

end cross
end FranklWang2026
namespace FranklWang2026
open Finset

section reduction
variable {α : Type*} [DecidableEq α]

/-- If at most `4` sets are forced (the sets of `s` plus one set through each uncovered point),
a covering `4`-wise union family gives a contradiction. -/
lemma no_cover [Fintype α] {F : Finset (Finset α)} (hcov : IsCovering F) (h4 : IsRUnion 4 F)
    (s : Finset (Finset α)) (hs : s ⊆ F) (hne : s.Nonempty)
    (hc : s.card + (univ \ s.sup id).card ≤ 4) : False := by
  choose D hD using hcov
  set t := s ∪ (univ \ s.sup id).image D
  apply h4 t (union_subset hs (by
      intro B hB; obtain ⟨x, -, rfl⟩ := mem_image.1 hB; exact (hD x).1))
    (hne.mono subset_union_left)
    ((card_union_le _ _).trans (by
      have := card_image_le (s := univ \ s.sup id) (f := D); omega))
  ext x
  simp only [mem_univ, iff_true]
  by_cases hx : x ∈ s.sup id
  · exact (show s.sup id ⊆ t.sup id from sup_mono subset_union_left) hx
  · have : D x ∈ t := mem_union_right _ (mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, hx⟩))
    exact mem_sup.2 ⟨D x, this, (hD x).2⟩

lemma card_link (F : Finset (Finset α)) (x : α) : (link F x).card = deg F x := by
  apply card_image_of_injOn
  intro A hA B hB h
  simp only at h
  rw [← insert_erase (mem_filter.1 hA).2, ← insert_erase (mem_filter.1 hB).2, h]

lemma mem_link {F : Finset (Finset α)} {x : α} {E : Finset α} (hE : E ∈ link F x) :
    insert x E ∈ F ∧ x ∉ E := by
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hE
  rw [insert_erase (mem_filter.1 hA).2]
  exact ⟨(mem_filter.1 hA).1, notMem_erase _ _⟩

lemma sup_pair (A B : Finset α) : ({A, B} : Finset (Finset α)).sup id = A ∪ B := by simp
lemma sup_triple (A B C : Finset α) :
    ({A, B, C} : Finset (Finset α)).sup id = A ∪ B ∪ C := by simp [union_assoc]

lemma card_compl_le [Fintype α] (X : Finset α) :
    (univ \ X).card = Fintype.card α - X.card := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ]

/-- **Observation 2.4**: for a covering `4`-wise union family, `t₂(F) ≥ 3`, i.e.
`|F₁ ∪ F₂| ≤ n - 3`; and if `|F₁ ∪ F₂| = n - 3` then `[n] \ (F₁ ∪ F₂)` is a hole of size `3`. -/
theorem observation_2_4 [Fintype α] (F : Finset (Finset α)) (hcov : IsCovering F)
    (h4 : IsRUnion 4 F) :
    (∀ A ∈ F, ∀ B ∈ F, (A ∪ B).card + 3 ≤ Fintype.card α) ∧
      (∀ A ∈ F, ∀ B ∈ F, (A ∪ B).card + 3 = Fintype.card α →
        IsHole F (univ \ (A ∪ B)) ∧ (univ \ (A ∪ B)).card = 3) := by
  have pa : ∀ A ∈ F, ∀ B ∈ F, (A ∪ B).card + 3 ≤ Fintype.card α := by
    intro A hA B hB
    by_contra hc
    apply no_cover hcov h4 {A, B} (by
        intro D hD; simp only [mem_insert, mem_singleton] at hD; rcases hD with rfl | rfl <;> assumption)
      (insert_nonempty _ _)
    rw [sup_pair, card_compl_le]
    have := card_insert_le A ({B} : Finset (Finset α))
    simp only [card_singleton] at this
    omega
  refine ⟨pa, fun A hA B hB heq => ?_⟩
  have hc3 : (univ \ (A ∪ B)).card = 3 := by rw [card_compl_le]; omega
  refine ⟨⟨card_pos.1 (by omega), fun D hD => ?_⟩, hc3⟩
  by_contra hc
  apply no_cover hcov h4 {A, B, D} (by
      intro E hE; simp only [mem_insert, mem_singleton] at hE
      rcases hE with rfl | rfl | rfl <;> assumption) (insert_nonempty _ _)
  rw [sup_triple]
  have h1 : univ \ (A ∪ B ∪ D) ⊆ (univ \ (A ∪ B)) \ (D ∩ (univ \ (A ∪ B))) := by
    intro x hx
    simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_inter, not_or] at hx ⊢
    tauto
  have h2 := card_le_card h1
  rw [card_sdiff_of_subset inter_subset_right, hc3] at h2
  have h3 : ({A, B, D} : Finset (Finset α)).card ≤ 3 := by
    refine (card_insert_le _ _).trans ?_
    have := card_insert_le B ({D} : Finset (Finset α)); simp only [card_singleton] at this; omega
  omega

/-- **Proposition 2.3** (the inequality): if a covering `4`-wise union family has a hole of size
`3`, then `δ(F) ≤ 2^{n-5}`; this uses the cited Theorem 2.1. (The paper's equality case,
`F = B_Z`, is not formalized here.) -/
theorem prop_2_3 [Fintype α] (H21 : CitedThm21 α) (F : Finset (Finset α)) (hcov : IsCovering F)
    (h4 : IsRUnion 4 F) (H : Finset α) (hH : IsHole F H) (h3 : H.card = 3) :
    (minDeg F : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3
  set H := ({a, b, c} : Finset α) with hHdef
  set Y := univ \ H
  have haH : a ∈ H := by rw [hHdef]; simp
  have hbH : b ∈ H := by rw [hHdef]; simp
  have hcH : c ∈ H := by rw [hHdef]; simp
  have hn : 3 ≤ Fintype.card α := by rw [← h3]; exact card_le_univ _
  have hY : Y.card = Fintype.card α - 3 := by rw [card_compl_le, h3]
  have hsub : ∀ i ∈ H, ∀ E ∈ link F i, E ⊆ Y := by
    intro i hi E hE y hy
    obtain ⟨hE1, hE2⟩ := mem_link hE
    simp only [Y, mem_sdiff, mem_univ, true_and]
    intro hyH
    have hyi : y ≠ i := fun h => hE2 (h ▸ hy)
    have : ({i, y} : Finset α) ⊆ insert i E ∩ H := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.2 ⟨mem_insert_self _ _, hi⟩
      · exact mem_inter.2 ⟨mem_insert_of_mem hy, hyH⟩
    have := (card_le_card this).trans (hH.2 _ hE1)
    rw [card_pair (Ne.symm hyi)] at this; omega
  have hcross : ∀ E1 ∈ link F a, ∀ E2 ∈ link F b, ∀ E3 ∈ link F c,
      (E1 ∪ E2 ∪ E3).card + 2 ≤ Y.card := by
    intro E1 h1 E2 h2 E3 h3'
    by_contra hcon
    have hU : E1 ∪ E2 ∪ E3 ⊆ Y := union_subset (union_subset (hsub a haH E1 h1)
      (hsub b hbH E2 h2)) (hsub c hcH E3 h3')
    apply no_cover hcov h4 {insert a E1, insert b E2, insert c E3} (by
        intro D hD; simp only [mem_insert, mem_singleton] at hD
        rcases hD with rfl | rfl | rfl
        · exact (mem_link h1).1
        · exact (mem_link h2).1
        · exact (mem_link h3').1) (insert_nonempty _ _)
    rw [sup_triple]
    have hsd : univ \ (insert a E1 ∪ insert b E2 ∪ insert c E3) ⊆ Y \ (E1 ∪ E2 ∪ E3) := by
      intro x hx
      simp only [Y, H, mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_singleton,
        not_or] at hx ⊢
      tauto
    have := card_le_card hsd
    rw [card_sdiff_of_subset hU] at this
    have h3c : ({insert a E1, insert b E2, insert c E3} : Finset (Finset α)).card ≤ 3 := by
      refine (card_insert_le _ _).trans ?_
      have := card_insert_le (insert b E2) ({insert c E3} : Finset (Finset α))
      simp only [card_singleton] at this; omega
    omega
  have hbound := H21 Y (link F a) (link F b) (link F c) (hsub a haH) (hsub b hbH)
    (hsub c hcH) hcross
  rw [card_link, card_link, card_link, hY] at hbound
  have hcast : (((Fintype.card α - 3 : ℕ) : ℤ) - 2) = (Fintype.card α : ℤ) - 5 := by
    rw [Nat.cast_sub hn]; ring
  rw [hcast] at hbound
  have hm : ∀ i, (minDeg F : ℝ) ≤ deg F i := fun i => Nat.cast_le.2 (minDeg_le F i)
  have e : ((2 : ℝ) ^ ((Fintype.card α : ℤ) - 5)) ^ 3 = (2 : ℝ) ^ (3 * ((Fintype.card α : ℤ) - 5)) := by
    rw [← zpow_natCast, ← zpow_mul]; ring_nf
  have hcube : (minDeg F : ℝ) ^ 3 ≤ ((2 : ℝ) ^ ((Fintype.card α : ℤ) - 5)) ^ 3 := by
    rw [e]
    calc (minDeg F : ℝ) ^ 3 = (minDeg F : ℝ) * minDeg F * minDeg F := by ring
      _ ≤ (deg F a : ℝ) * deg F b * deg F c :=
          mul_le_mul (mul_le_mul (hm a) (hm b) (by positivity) (by positivity)) (hm c)
            (by positivity) (by positivity)
      _ ≤ _ := hbound
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).1 hcube

end reduction
end FranklWang2026
namespace FranklWang2026
open Finset

section reduction2
variable {α : Type*} [DecidableEq α]

lemma trace_cross [Fintype α] {F : Finset (Finset α)} (h4 : IsRUnion 4 F) (p q : α)
    (Yj O1 O2 : Finset α) (h1 : O1 ∈ F) (h2 : O2 ∈ F)
    (hall : ∀ x, x ∈ Yj ∨ x ∈ O1 ∨ x ∈ O2 ∨ x = p ∨ x = q) :
    IsCrossUnionOn Yj (trace (link F p) Yj) (trace (link F q) Yj) := by
  intro T hT T' hT' heq
  obtain ⟨E, hE, rfl⟩ := mem_image.1 hT
  obtain ⟨E', hE', rfl⟩ := mem_image.1 hT'
  obtain ⟨x, hx⟩ := union_ne_of h4 (by norm_num) ![insert p E, insert q E', O1, O2] (by
    intro i; fin_cases i
    · exact (mem_link hE).1
    · exact (mem_link hE').1
    · exact h1
    · exact h2)
  have hx0 := hx 0
  have hx1 := hx 1
  have hx2 := hx 2
  have hx3 := hx 3
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mem_insert, not_or] at hx0 hx1 hx2 hx3
  rcases hall x with h | h | h | h | h
  · have : x ∈ E ∩ Yj ∪ E' ∩ Yj := by rw [heq]; exact h
    rcases mem_union.1 this with h' | h'
    · exact hx0.2 (mem_inter.1 h').1
    · exact hx1.2 (mem_inter.1 h').1
  · exact hx2 h
  · exact hx3 h
  · exact hx0.1 h
  · exact hx1.1 h

/-- **Proposition 2.5** (the non-strict inequality; covering is not needed): if `F` is `4`-wise union and
three members cover `n - 2` points (`t₃(F) = 2`), then `δ(F) ≤ 2^{n-5}`. -/
theorem prop_2_5_le [Fintype α] (F : Finset (Finset α))
    (h4 : IsRUnion 4 F) (A B C : Finset α) (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F)
    (h2 : (A ∪ B ∪ C).card + 2 = Fintype.card α) :
    (minDeg F : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) := by
  set U := A ∪ B ∪ C with hUdef
  obtain ⟨p, q, hpq, hPQ⟩ := card_eq_two.1 (show (univ \ U).card = 2 by
    rw [card_compl_le]; omega)
  have hall : ∀ x, x ∈ U ∨ x = p ∨ x = q := by
    intro x
    by_cases hx : x ∈ U
    · exact Or.inl hx
    · have : x ∈ univ \ U := mem_sdiff.2 ⟨mem_univ _, hx⟩
      rw [hPQ] at this; simp only [mem_insert, mem_singleton] at this; exact Or.inr this
  have hpU : p ∉ U := by
    have : p ∈ univ \ U := by rw [hPQ]; simp
    exact (mem_sdiff.1 this).2
  have hqU : q ∉ U := by
    have : q ∈ univ \ U := by rw [hPQ]; simp
    exact (mem_sdiff.1 this).2
  have hnot : ∀ D ∈ F, p ∈ D → q ∉ D := by
    intro D hD hp hq
    obtain ⟨x, hx⟩ := union_ne_of h4 (by norm_num) ![A, B, C, D] (by
      intro i; fin_cases i
      · exact hA
      · exact hB
      · exact hC
      · exact hD)
    have hx0 := hx 0
    have hx1 := hx 1
    have hx2 := hx 2
    have hx3 := hx 3
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hx0 hx1 hx2 hx3
    rcases hall x with h | rfl | rfl
    · simp only [hUdef, mem_union] at h; tauto
    · exact hx3 hp
    · exact hx3 hq
  have hLsub : ∀ r, (r = p ∨ r = q) → ∀ E ∈ link F r, E ⊆ U := by
    intro r hr E hE y hy
    obtain ⟨hE1, hE2⟩ := mem_link hE
    have hyr : y ≠ r := fun h => hE2 (h ▸ hy)
    rcases hall y with h | h | h
    · exact h
    · have hpE : p ∈ E := by rw [← h]; exact hy
      rcases hr with hr | hr
      · exact absurd (h.trans hr.symm) hyr
      · exact absurd (by rw [hr]; exact mem_insert_self q E)
          (hnot _ hE1 (mem_insert_of_mem hpE))
    · have hqE : q ∈ E := by rw [← h]; exact hy
      rcases hr with hr | hr
      · exact absurd (mem_insert_of_mem hqE)
          (hnot _ hE1 (by rw [hr]; exact mem_insert_self p E))
      · exact absurd (h.trans hr.symm) hyr
  set Y : Fin 3 → Finset α := ![A, B \ A, C \ (A ∪ B)] with hYdef
  have hUY : ∀ x ∈ U, x ∈ univ.sup Y := by
    intro x hx
    rw [mem_sup]
    rw [hUdef, mem_union, mem_union] at hx
    by_cases ha : x ∈ A
    · exact ⟨0, mem_univ _, ha⟩
    by_cases hb : x ∈ B
    · exact ⟨1, mem_univ _, mem_sdiff.2 ⟨hb, ha⟩⟩
    · have hc : x ∈ C := by tauto
      exact ⟨2, mem_univ _, mem_sdiff.2 ⟨hc, by rw [mem_union]; tauto⟩⟩
  have hc0 : IsCrossUnionOn A (trace (link F p) A) (trace (link F q) A) :=
    trace_cross h4 p q A B C hB hC (fun x => by
      rcases hall x with h | h | h
      · rw [hUdef, mem_union, mem_union] at h; tauto
      · tauto
      · tauto)
  have hc1 : IsCrossUnionOn (B \ A) (trace (link F p) (B \ A)) (trace (link F q) (B \ A)) :=
    trace_cross h4 p q (B \ A) A C hA hC (fun x => by
      rcases hall x with h | h | h
      · rw [hUdef, mem_union, mem_union] at h; rw [mem_sdiff]; tauto
      · tauto
      · tauto)
  have hc2 : IsCrossUnionOn (C \ (A ∪ B)) (trace (link F p) (C \ (A ∪ B)))
      (trace (link F q) (C \ (A ∪ B))) :=
    trace_cross h4 p q (C \ (A ∪ B)) A B hA hB (fun x => by
      rcases hall x with h | h | h
      · rw [hUdef, mem_union, mem_union] at h; rw [mem_sdiff, mem_union]; tauto
      · tauto
      · tauto)
  have hcross : ∀ j, IsCrossUnionOn (Y j) (trace (link F p) (Y j)) (trace (link F q) (Y j)) := by
    intro j
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
  have hTp := trace_product Y (link F p) (fun E hE => fun x hx =>
    hUY x (hLsub p (Or.inl rfl) E hE hx))
  have hTq := trace_product Y (link F q) (fun E hE => fun x hx =>
    hUY x (hLsub q (Or.inr rfl) E hE hx))
  rw [card_link] at hTp hTq
  have hj : ∀ j, ((trace (link F p) (Y j)).card : ℝ) * (trace (link F q) (Y j)).card ≤
      (2 : ℝ) ^ (2 * (Y j).card) / 4 := fun j =>
    cross_union_prod (Y j) _ _ (fun T hT => by obtain ⟨E, -, rfl⟩ := mem_image.1 hT; exact inter_subset_right)
      (fun T hT => by obtain ⟨E, -, rfl⟩ := mem_image.1 hT; exact inter_subset_right) (hcross j)
  have hsizes : A.card + (B \ A).card + (C \ (A ∪ B)).card = U.card := by
    have e1 := card_sdiff_add_card (s := B) (t := A)
    have e2 := card_sdiff_add_card (s := C) (t := A ∪ B)
    rw [union_comm B A] at e1
    rw [hUdef, union_comm (A ∪ B) C]
    omega
  have hdd : (deg F p : ℝ) * deg F q ≤ (2 : ℝ) ^ (2 * U.card) / 64 := by
    have hp' : (deg F p : ℝ) ≤ ∏ j, ((trace (link F p) (Y j)).card : ℝ) :=
      (Nat.cast_le.2 hTp).trans_eq (Nat.cast_prod _ _)
    have hq' : (deg F q : ℝ) ≤ ∏ j, ((trace (link F q) (Y j)).card : ℝ) :=
      (Nat.cast_le.2 hTq).trans_eq (Nat.cast_prod _ _)
    calc (deg F p : ℝ) * deg F q
        ≤ (∏ j, ((trace (link F p) (Y j)).card : ℝ)) * ∏ j, ((trace (link F q) (Y j)).card : ℝ) :=
          mul_le_mul hp' hq' (Nat.cast_nonneg _) (prod_nonneg fun j _ => Nat.cast_nonneg _)
      _ = ∏ j, (((trace (link F p) (Y j)).card : ℝ) * (trace (link F q) (Y j)).card) :=
          (prod_mul_distrib).symm
      _ ≤ ∏ j : Fin 3, (2 : ℝ) ^ (2 * (Y j).card) / 4 :=
          prod_le_prod (fun j _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun j _ => hj j)
      _ = (2 : ℝ) ^ (2 * U.card) / 64 := by
          rw [Fin.prod_univ_three, ← hsizes]
          show (2 : ℝ) ^ (2 * A.card) / 4 * ((2 : ℝ) ^ (2 * (B \ A).card) / 4) *
            ((2 : ℝ) ^ (2 * (C \ (A ∪ B)).card) / 4) = _
          rw [mul_add, mul_add, pow_add, pow_add]; ring
  have hm : ∀ i, (minDeg F : ℝ) ≤ deg F i := fun i => Nat.cast_le.2 (minDeg_le F i)
  have hsq : (minDeg F : ℝ) ^ 2 ≤ ((2 : ℝ) ^ ((Fintype.card α : ℤ) - 5)) ^ 2 := by
    have hU : U.card + 2 = Fintype.card α := h2
    rw [show ((Fintype.card α : ℤ) - 5) = (Fintype.card α : ℤ) - ((5 : ℕ) : ℤ) by norm_num,
      two_pow_sub, ← hU]
    calc (minDeg F : ℝ) ^ 2 = (minDeg F : ℝ) * minDeg F := by ring
      _ ≤ (deg F p : ℝ) * deg F q := mul_le_mul (hm p) (hm q) (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ (2 * U.card) / 64 := hdd
      _ = ((2 : ℝ) ^ (U.card + 2) / 2 ^ 5) ^ 2 := by
          rw [div_pow, ← pow_mul, ← pow_mul]; ring_nf
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).1 hsq

/-- The downward closure of `F`. -/
def downClosure [Fintype α] (F : Finset (Finset α)) : Finset (Finset α) :=
  univ.filter (fun B => ∃ A ∈ F, B ⊆ A)

lemma subset_downClosure [Fintype α] (F : Finset (Finset α)) : F ⊆ downClosure F :=
  fun A hA => mem_filter.2 ⟨mem_univ _, A, hA, Subset.refl _⟩

lemma downClosure_isDownset [Fintype α] (F : Finset (Finset α)) : IsDownset (downClosure F) := by
  intro A hA B hB
  obtain ⟨-, C, hC, hAC⟩ := mem_filter.1 hA
  exact mem_filter.2 ⟨mem_univ _, C, hC, hB.trans hAC⟩

lemma downClosure_isRUnion [Fintype α] {r : ℕ} (F : Finset (Finset α)) (h : IsRUnion r F) :
    IsRUnion r (downClosure F) := by
  intro s hs hne hc hsup
  have : ∀ B ∈ s, ∃ A ∈ F, B ⊆ A := fun B hB => (mem_filter.1 (hs hB)).2
  choose! f hf using this
  apply h (s.image f) (fun A hA => by obtain ⟨B, hB, rfl⟩ := mem_image.1 hA; exact (hf B hB).1)
    (hne.image f) ((card_image_le).trans hc)
  apply eq_univ_of_forall
  intro x
  have : x ∈ s.sup id := hsup ▸ mem_univ x
  obtain ⟨B, hB, hxB⟩ := mem_sup.1 this
  exact mem_sup.2 ⟨f B, mem_image_of_mem _ hB, (hf B hB).2 hxB⟩

lemma minDeg_mono [Fintype α] {F G : Finset (Finset α)} (h : F ⊆ G) : minDeg F ≤ minDeg G := by
  rcases isEmpty_or_nonempty α with hα | hne
  · rw [minDeg_of_isEmpty F]; exact Nat.zero_le _
  · exact le_ciInf (fun x => (minDeg_le F x).trans (card_le_card (filter_subset_filter _ h)))

/-- **Theorem 1.5, conditional on the cited results**: assuming Theorem 2.1 (Frankl 1991) and
Theorem 1.3(ii) (Frankl 2019), which the paper cites without proof, every `4`-wise union family
has `δ(F) ≤ 2^{n-5}`. -/
theorem daykin_four_of_cited [Fintype α] (H21 : CitedThm21 α) (H13 : CitedThm13ii α)
    (F : Finset (Finset α)) (h4 : IsRUnion 4 F) :
    (minDeg F : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) := by positivity
  by_cases hcov : IsCovering F
  swap
  · unfold IsCovering at hcov
    push Not at hcov
    obtain ⟨x, hx⟩ := hcov
    have h0 : deg F x = 0 := by
      rw [deg, card_eq_zero, filter_eq_empty_iff]; exact hx
    have := minDeg_le F x
    rw [h0, Nat.le_zero] at this
    rw [this]; simpa using hpos.le
  set G := downClosure F
  have hG4 : IsRUnion 4 G := downClosure_isRUnion F h4
  have hGd : IsDownset G := downClosure_isDownset F
  have hGcov : IsCovering G := fun x => by
    obtain ⟨A, hA, hx⟩ := hcov x; exact ⟨A, subset_downClosure F hA, hx⟩
  have hmono : (minDeg F : ℝ) ≤ minDeg G := Nat.cast_le.2 (minDeg_mono (subset_downClosure F))
  refine hmono.trans ?_
  obtain ⟨-, obsB⟩ := observation_2_4 G hGcov hG4
  by_cases hA : ∃ A ∈ G, ∃ B ∈ G, (A ∪ B).card + 3 = Fintype.card α
  · obtain ⟨A, hA, B, hB, he⟩ := hA
    obtain ⟨hole, h3⟩ := obsB A hA B hB he
    exact prop_2_3 H21 G hGcov hG4 _ hole h3
  by_cases hB : ∃ A ∈ G, ∃ B ∈ G, ∃ C ∈ G, Fintype.card α < (A ∪ B ∪ C).card + 3
  · obtain ⟨A, hA, B, hB, C, hC, hlt⟩ := hB
    have he : (A ∪ B ∪ C).card + 2 = Fintype.card α := by
      by_contra hne
      have hle : (A ∪ B ∪ C).card ≤ Fintype.card α := card_le_univ _
      apply no_cover hGcov hG4 {A, B, C} (by
          intro D hD; simp only [mem_insert, mem_singleton] at hD
          rcases hD with rfl | rfl | rfl <;> assumption) (insert_nonempty _ _)
      rw [sup_triple, card_compl_le]
      have h3c : ({A, B, C} : Finset (Finset α)).card ≤ 3 := by
        refine (card_insert_le _ _).trans ?_
        have := card_insert_le B ({C} : Finset (Finset α)); simp only [card_singleton] at this; omega
      omega
    exact prop_2_5_le G hG4 A B C hA hB hC he
  · push Not at hB
    have hcard := H13 G hGcov hG4 (fun A hA B hB' C hC => hB A hA B hB' C hC)
    have := fourier_case G hG4 hGd hcard
    linarith

end reduction2
end FranklWang2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
open FranklWang2026 in
theorem solution {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (h3 : IsRUnion 3 F)
    (hd : IsDownset F) :
    (minDeg F : ℝ) / 2 ^ Fintype.card α ≤
        density F * (1 - 2 * density F) / (2 * (1 - density F)) ∧
      (density F ≤ 9 / 32 → (minDeg F : ℝ) / 2 ^ Fintype.card α ≤ 63 / 736) := by
  apply FranklWang2026.three_wise_remark_arch <;> assumption
