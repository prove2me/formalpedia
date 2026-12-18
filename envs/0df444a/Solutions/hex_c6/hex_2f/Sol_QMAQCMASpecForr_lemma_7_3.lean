-- Prove2me | solution 1 for QMAQCMASpecForr.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:41:07.189935+00:00
-- url     : https://prove2.me/submissions/a5a1168a-72d6-44a8-9976-5e2d84e6bdfc

import Mathlib
import Definitions.hex_33.hex_8f.Def_QMAQCMASpecForr_Strong
import Theorems.hex_49.hex_30.Thm_QMAQCMASpecForr_claim_7_5
import Theorems.hex_28.hex_a5.Thm_QMAQCMASpecForr_claim_7_7
import Theorems.hex_86.hex_e4.Thm_QMAQCMASpecForr_claim_7_8

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical

namespace Lemma73Proof

variable {n : ℕ}

/-- The character `y ↦ (−1)^{y·z}` as a real number. -/
noncomputable def chi (z y : Cube n) : ℝ := if dotC y z then -1 else 1

lemma neg_one_pow_card {α : Type} (s : Finset α) :
    ((-1 : ℝ) ^ s.card) = if Odd s.card then -1 else 1 := by
  split_ifs with h
  · exact h.neg_one_pow
  · rw [Nat.not_odd_iff_even] at h
    exact h.neg_one_pow

/-- Product form of the character. -/
lemma chi_eq_prod (z y : Cube n) : chi z y = ∏ b, (if y b && z b then (-1 : ℝ) else 1) := by
  unfold chi dotC
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [neg_one_pow_card]
  simp only [decide_eq_true_eq]

lemma dotC_comm (x y : Cube n) : dotC x y = dotC y x := by
  unfold dotC
  congr 3
  ext i
  simp [Bool.and_comm]

/-- Orthogonality of characters. -/
lemma sum_chi (z : Cube n) : ∑ y : Cube n, chi z y = if z = zeroC n then (2 : ℝ) ^ n else 0 := by
  simp_rw [chi_eq_prod]
  have h := Finset.sum_prod_piFinset (ι := Fin n) (Finset.univ : Finset Bool)
    (fun b c => if c && z b then (-1 : ℝ) else 1)
  rw [Fintype.piFinset_univ] at h
  rw [h]
  have hb : ∀ b : Fin n, (∑ c : Bool, (if c && z b then (-1 : ℝ) else 1)) =
      if z b then 0 else 2 := by
    intro b
    cases hz : z b <;> simp [hz] <;> norm_num
  simp_rw [hb]
  split_ifs with hz
  · subst hz
    simp [zeroC]
  · have : ∃ b, z b = true := by
      by_contra hc
      push Not at hc
      apply hz
      funext b
      simpa [zeroC] using hc b
    obtain ⟨b, hb⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    simp [hb]

/-- The product of characters along an index tuple is the character of the XOR. -/
lemma prod_chi_xorSum {ℓ m : ℕ} (s : Fin ℓ → Cube n) (idx : Fin m → Fin ℓ) (y : Cube n) :
    ∏ j, chi (s (idx j)) y = chi (xorSum s idx) y := by
  simp_rw [chi_eq_prod]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro b _
  unfold xorSum
  cases hy : y b
  · simp
  · simp only [Bool.true_and]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, neg_one_pow_card]
    simp

lemma sum_chi_xorSum {ℓ m : ℕ} (s : Fin ℓ → Cube n) (idx : Fin m → Fin ℓ) :
    ∑ y : Cube n, ∏ j, chi (s (idx j)) y =
      if xorSum s idx = zeroC n then (2 : ℝ) ^ n else 0 := by
  simp_rw [prod_chi_xorSum]
  exact sum_chi _

lemma gammaS_eq {ℓ : ℕ} (s : Fin ℓ → Cube n) (y : Cube n) :
    gammaS s y = (1 / (ℓ : ℝ)) * (∑ i, chi (s i) y) ^ 2 := rfl

/-- Moments of `γ`: `2^{-n} ∑_y γ_y^k = ℓ^{-k} #{idx ∈ [ℓ]^{2k} : XOR = 0}`. -/
lemma moment_eq {ℓ : ℕ} (s : Fin ℓ → Cube n) (k : ℕ) :
    (1 / (2 : ℝ) ^ n) * ∑ y : Cube n, gammaS s y ^ k =
      (1 / (ℓ : ℝ)) ^ k *
        ((Finset.univ.filter fun idx : Fin (2 * k) → Fin ℓ => xorSum s idx = zeroC n).card : ℝ) := by
  have h1 : ∀ y, gammaS s y ^ k =
      (1 / (ℓ : ℝ)) ^ k * ∑ idx : Fin (2 * k) → Fin ℓ, ∏ j, chi (s (idx j)) y := by
    intro y
    rw [gammaS_eq, mul_pow, ← pow_mul, Fintype.sum_pow]
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [sum_chi_xorSum]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp


/-- Trivial index tuples have XOR zero. -/
lemma xorSum_eq_zero_of_trivial {ℓ m : ℕ} (s : Fin ℓ → Cube n) (idx : Fin m → Fin ℓ)
    (h : TrivialIdx idx) : xorSum s idx = zeroC n := by
  funext b
  simp only [xorSum, zeroC, decide_eq_false_iff_not, Nat.not_odd_iff_even]
  have hc : (Finset.univ.filter fun j => s (idx j) b = true).card =
      ∑ i ∈ Finset.univ.filter (fun i => s i b = true),
        (Finset.univ.filter fun j => idx j = i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := idx) (t := Finset.univ.filter (fun i => s i b = true))]
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h2⟩
        exact h2
      · intro h2
        exact ⟨by rw [h2]; exact hi, h2⟩
    · intro j hj
      simpa using hj
  rw [hc]
  exact Finset.even_sum _ fun i _ => h i

/-- The number of trivial tuples of length `m + 2` is at most `(m+1) ℓ` times that of length `m`. -/
noncomputable def numTriv (ℓ m : ℕ) : ℕ :=
  (Finset.univ.filter fun idx : Fin m → Fin ℓ => TrivialIdx idx).card

lemma card_filter_succ_succAbove {ℓ m : ℕ} (idx : Fin (m + 2) → Fin ℓ) (j : Fin (m + 1))
    (v : Fin ℓ) :
    (Finset.univ.filter fun p : Fin (m + 2) => idx p = v).card =
      (if idx 0 = v then 1 else 0) + (if idx j.succ = v then 1 else 0) +
        (Finset.univ.filter fun k : Fin m => idx (j.succAbove k).succ = v).card := by
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succAbove _ j]
  ring

lemma numTriv_succ_succ (ℓ m : ℕ) : numTriv ℓ (m + 2) ≤ (m + 1) * ℓ * numTriv ℓ m := by
  unfold numTriv
  set Tm := Finset.univ.filter fun idx : Fin m → Fin ℓ => TrivialIdx idx with hTm
  -- each trivial tuple has a position `j.succ` with the same value as position `0`
  have hsub : (Finset.univ.filter fun idx : Fin (m + 2) → Fin ℓ => TrivialIdx idx) ⊆
      Finset.univ.biUnion fun j : Fin (m + 1) =>
        Finset.univ.filter fun idx : Fin (m + 2) → Fin ℓ =>
          idx j.succ = idx 0 ∧ TrivialIdx (fun k : Fin m => idx (j.succAbove k).succ) := by
    intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    have h0 := hidx (idx 0)
    -- the value `idx 0` occurs at some other position
    have hex : ∃ j : Fin (m + 1), idx j.succ = idx 0 := by
      by_contra hc
      push Not at hc
      have : (Finset.univ.filter fun p : Fin (m + 2) => idx p = idx 0) = {0} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hp
          by_contra hp0
          obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.mpr hp0
          exact hc q hp
        · intro hp
          rw [hp]
      rw [this, Finset.card_singleton] at h0
      exact Nat.not_even_one h0
    obtain ⟨j, hj⟩ := hex
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨j, hj, ?_⟩
    intro v
    have hc := card_filter_succ_succAbove idx j v
    have hv := hidx v
    rw [hc, hj] at hv
    by_cases h0v : idx 0 = v
    · simp only [h0v, if_true] at hv
      have : (1 + 1 + (Finset.univ.filter fun k : Fin m => idx (j.succAbove k).succ = v).card) =
          (Finset.univ.filter fun k : Fin m => idx (j.succAbove k).succ = v).card + 2 := by ring
      rw [this, Nat.even_add] at hv
      exact hv.mpr even_two
    · simp only [h0v, if_false, zero_add] at hv
      exact hv
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le).trans ?_
  have hfib : ∀ j : Fin (m + 1), (Finset.univ.filter fun idx : Fin (m + 2) → Fin ℓ =>
      idx j.succ = idx 0 ∧ TrivialIdx (fun k : Fin m => idx (j.succAbove k).succ)).card ≤
        ℓ * Tm.card := by
    intro j
    have hinj := Finset.card_le_card_of_injOn
      (s := Finset.univ.filter fun idx : Fin (m + 2) → Fin ℓ =>
        idx j.succ = idx 0 ∧ TrivialIdx (fun k : Fin m => idx (j.succAbove k).succ))
      (t := (Finset.univ : Finset (Fin ℓ)) ×ˢ Tm)
      (fun idx => (idx 0, fun k : Fin m => idx (j.succAbove k).succ))
      (by
        intro idx hidx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hidx
        simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and,
          hTm, Finset.coe_filter, Set.mem_ofPred_eq]
        exact ⟨Finset.mem_univ _, hidx.2⟩)
      (by
        intro idx hidx idx' hidx' heq
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hidx hidx'
        simp only [Prod.mk.injEq] at heq
        obtain ⟨h0, hrest⟩ := heq
        funext p
        refine Fin.cases ?_ (fun q => ?_) p
        · exact h0
        · by_cases hq : q = j
          · subst hq
            rw [hidx.1, hidx'.1, h0]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hq
            exact congrFun hrest k)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hinj
    exact hinj
  calc ∑ j : Fin (m + 1), (Finset.univ.filter fun idx : Fin (m + 2) → Fin ℓ =>
        idx j.succ = idx 0 ∧ TrivialIdx (fun k : Fin m => idx (j.succAbove k).succ)).card
      ≤ ∑ _j : Fin (m + 1), ℓ * Tm.card := Finset.sum_le_sum fun j _ => hfib j
    _ = (m + 1) * ℓ * Tm.card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

lemma numTriv_zero (ℓ : ℕ) : numTriv ℓ 0 = 1 := by
  unfold numTriv
  rw [Finset.card_eq_one]
  refine ⟨Fin.elim0, ?_⟩
  ext idx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro _
    funext i
    exact Fin.elim0 i
  · intro _ i
    simp

lemma numTriv_six (ℓ : ℕ) : numTriv ℓ 6 ≤ 15 * ℓ ^ 3 := by
  have h6 := numTriv_succ_succ ℓ 4
  have h4 := numTriv_succ_succ ℓ 2
  have h2 := numTriv_succ_succ ℓ 0
  rw [numTriv_zero] at h2
  calc numTriv ℓ 6 ≤ (4 + 1) * ℓ * numTriv ℓ 4 := h6
    _ ≤ (4 + 1) * ℓ * ((2 + 1) * ℓ * numTriv ℓ 2) := Nat.mul_le_mul_left _ h4
    _ ≤ (4 + 1) * ℓ * ((2 + 1) * ℓ * ((0 + 1) * ℓ * 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ = 15 * ℓ ^ 3 := by ring


lemma xorSum_pair_eq {ℓ : ℕ} (s : Fin ℓ → Cube n) (a b : Fin ℓ) (hab : s a = s b) :
    xorSum s (![a, b] : Fin 2 → Fin ℓ) = zeroC n := by
  funext c
  simp only [xorSum, zeroC, decide_eq_false_iff_not, Nat.not_odd_iff_even]
  rw [Finset.card_filter, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hab]
  exact ⟨_, rfl⟩

lemma card_vec2 {ℓ : ℕ} (a b v : Fin ℓ) :
    (Finset.univ.filter fun p : Fin 2 => (![a, b] : Fin 2 → Fin ℓ) p = v).card =
      (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_two]
  by_cases hav : a = v <;> by_cases hbv : b = v <;> simp [hav, hbv]

lemma card_vec4 {ℓ : ℕ} (a b c d v : Fin ℓ) :
    (Finset.univ.filter fun p : Fin 4 => (![a, b, c, d] : Fin 4 → Fin ℓ) p = v).card =
      (if a = v then 1 else 0) + (if b = v then 1 else 0) + (if c = v then 1 else 0) +
        (if d = v then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  by_cases hav : a = v <;> by_cases hbv : b = v <;> by_cases hcv : c = v <;>
    by_cases hdv : d = v <;> simp [hav, hbv, hcv, hdv]

/-- Good tuples have distinct entries. -/
lemma good_injective {ℓ : ℕ} (s : Fin ℓ → Cube n) (hs : IsGood s) : Function.Injective s := by
  intro a b hab
  by_contra hne
  have h := hs 1 (by simp) (![a, b] : Fin 2 → Fin ℓ) (xorSum_pair_eq s a b hab)
  have ha := h a
  change Even (Finset.univ.filter fun p : Fin 2 => (![a, b] : Fin 2 → Fin ℓ) p = a).card at ha
  rw [card_vec2] at ha
  simp only [if_true, show b ≠ a from fun h' => hne h'.symm, if_false] at ha
  exact Nat.not_even_one ha

lemma trivial_vec4 {ℓ : ℕ} (a b c d : Fin ℓ)
    (h : ∀ v, Even ((if a = v then 1 else 0) + (if b = v then 1 else 0) +
      (if c = v then 1 else 0) + (if d = v then 1 else 0))) :
    TrivialIdx (![a, b, c, d] : Fin 4 → Fin ℓ) := by
  intro v
  rw [card_vec4]
  exact h v

/-- `#{idx ∈ [ℓ]^2 : XOR = 0} ≥ ℓ`. -/
lemma count2_ge {ℓ : ℕ} (s : Fin ℓ → Cube n) :
    ℓ ≤ (Finset.univ.filter fun idx : Fin (2 * 1) → Fin ℓ => xorSum s idx = zeroC n).card := by
  have himg : (Finset.univ.image fun a : Fin ℓ => (![a, a] : Fin 2 → Fin ℓ)) ⊆
      Finset.univ.filter fun idx : Fin (2 * 1) → Fin ℓ => xorSum s idx = zeroC n := by
    intro idx hidx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hidx
    obtain ⟨a, rfl⟩ := hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact xorSum_pair_eq s a a rfl
  have hcard : (Finset.univ.image fun a : Fin ℓ => (![a, a] : Fin 2 → Fin ℓ)).card = ℓ := by
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro a a' h
    have := congrFun h 0
    simpa using this
  have := Finset.card_le_card himg
  omega

/-- `#{idx ∈ [ℓ]^4 : XOR = 0} ≥ 3ℓ² − 3ℓ`. -/
lemma count4_ge {ℓ : ℕ} (s : Fin ℓ → Cube n) :
    3 * ℓ ^ 2 ≤ (Finset.univ.filter fun idx : Fin (2 * 2) → Fin ℓ =>
      xorSum s idx = zeroC n).card + 3 * ℓ := by
  set X := Finset.univ.filter fun idx : Fin (2 * 2) → Fin ℓ => xorSum s idx = zeroC n with hX
  set P1 := Finset.univ.image fun p : Fin ℓ × Fin ℓ => (![p.1, p.1, p.2, p.2] : Fin 4 → Fin ℓ)
  set P2 := Finset.univ.image fun p : Fin ℓ × Fin ℓ => (![p.1, p.2, p.1, p.2] : Fin 4 → Fin ℓ)
  set P3 := Finset.univ.image fun p : Fin ℓ × Fin ℓ => (![p.1, p.2, p.2, p.1] : Fin 4 → Fin ℓ)
  set D := Finset.univ.image fun a : Fin ℓ => (![a, a, a, a] : Fin 4 → Fin ℓ)
  have hev : ∀ (a b v : Fin ℓ), Even ((if a = v then 1 else 0) + (if a = v then 1 else 0) +
      (if b = v then 1 else 0) + (if b = v then 1 else 0)) := by
    intro a b v
    split_ifs <;> decide
  have hev2 : ∀ (a b v : Fin ℓ), Even ((if a = v then 1 else 0) + (if b = v then 1 else 0) +
      (if a = v then 1 else 0) + (if b = v then 1 else 0)) := by
    intro a b v
    split_ifs <;> decide
  have hev3 : ∀ (a b v : Fin ℓ), Even ((if a = v then 1 else 0) + (if b = v then 1 else 0) +
      (if b = v then 1 else 0) + (if a = v then 1 else 0)) := by
    intro a b v
    split_ifs <;> decide
  have hP1 : P1 ⊆ X := by
    intro idx hidx
    simp only [P1, Finset.mem_image, Finset.mem_univ, true_and] at hidx
    obtain ⟨p, rfl⟩ := hidx
    simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and]
    exact xorSum_eq_zero_of_trivial s _ (trivial_vec4 _ _ _ _ (hev p.1 p.2))
  have hP2 : P2 ⊆ X := by
    intro idx hidx
    simp only [P2, Finset.mem_image, Finset.mem_univ, true_and] at hidx
    obtain ⟨p, rfl⟩ := hidx
    simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and]
    exact xorSum_eq_zero_of_trivial s _ (trivial_vec4 _ _ _ _ (hev2 p.1 p.2))
  have hP3 : P3 ⊆ X := by
    intro idx hidx
    simp only [P3, Finset.mem_image, Finset.mem_univ, true_and] at hidx
    obtain ⟨p, rfl⟩ := hidx
    simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and]
    exact xorSum_eq_zero_of_trivial s _ (trivial_vec4 _ _ _ _ (hev3 p.1 p.2))
  have hinj : ∀ (f : Fin ℓ × Fin ℓ → (Fin 4 → Fin ℓ)),
      (∀ p, f p 0 = p.1) → (∀ p, f p 3 = p.1 ∨ f p 3 = p.2) → (∀ p, f p 1 = p.2 ∨ f p 2 = p.2) →
      Function.Injective f → (Finset.univ.image f).card = ℓ ^ 2 := by
    intro f _ _ _ hf
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, sq]
  have c1 : P1.card = ℓ ^ 2 := by
    apply hinj _ (fun p => rfl) (fun p => Or.inr rfl) (fun p => Or.inr rfl)
    intro p q h
    have h0 := congrFun h 0
    have h3 := congrFun h 3
    simp at h0 h3
    exact Prod.ext h0 h3
  have c2 : P2.card = ℓ ^ 2 := by
    apply hinj _ (fun p => rfl) (fun p => Or.inr rfl) (fun p => Or.inl rfl)
    intro p q h
    have h0 := congrFun h 0
    have h3 := congrFun h 3
    simp at h0 h3
    exact Prod.ext h0 h3
  have c3 : P3.card = ℓ ^ 2 := by
    apply hinj _ (fun p => rfl) (fun p => Or.inl rfl) (fun p => Or.inl rfl)
    intro p q h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact Prod.ext h0 h1
  have cD : D.card ≤ ℓ := by
    refine Finset.card_image_le.trans ?_
    simp
  have hmemD : ∀ a : Fin ℓ, (![a, a, a, a] : Fin 4 → Fin ℓ) ∈ D := by
    intro a
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  have i12 : P1 ∩ P2 ⊆ D := by
    intro idx hidx
    rw [Finset.mem_inter] at hidx
    obtain ⟨h1, h2⟩ := hidx
    simp only [P1, P2, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨p, rfl⟩ := h1
    obtain ⟨q, hq⟩ := h2
    have e0 := congrFun hq 0
    have e2 := congrFun hq 2
    simp at e0 e2
    have hp : p.2 = p.1 := by rw [← e0, ← e2]
    rw [hp]
    exact hmemD p.1
  have i13 : P1 ∩ P3 ⊆ D := by
    intro idx hidx
    rw [Finset.mem_inter] at hidx
    obtain ⟨h1, h2⟩ := hidx
    simp only [P1, P3, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨p, rfl⟩ := h1
    obtain ⟨q, hq⟩ := h2
    have e0 := congrFun hq 0
    have e3 := congrFun hq 3
    simp at e0 e3
    have hp : p.2 = p.1 := by rw [← e0, ← e3]
    rw [hp]
    exact hmemD p.1
  have i23 : P2 ∩ P3 ⊆ D := by
    intro idx hidx
    rw [Finset.mem_inter] at hidx
    obtain ⟨h1, h2⟩ := hidx
    simp only [P2, P3, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨p, rfl⟩ := h1
    obtain ⟨q, hq⟩ := h2
    have e0 := congrFun hq 0
    have e3 := congrFun hq 3
    simp at e0 e3
    have hp : p.2 = p.1 := by rw [← e0, ← e3]
    rw [hp]
    exact hmemD p.1
  have u12 := Finset.card_union_add_card_inter P1 P2
  have u123 := Finset.card_union_add_card_inter (P1 ∪ P2) P3
  have hdist : (P1 ∪ P2) ∩ P3 ⊆ (P1 ∩ P3) ∪ (P2 ∩ P3) := by
    rw [Finset.union_inter_distrib_right]
  have k1 := Finset.card_le_card hdist
  have k2 := Finset.card_union_le (P1 ∩ P3) (P2 ∩ P3)
  have k3 := Finset.card_le_card i12
  have k4 := Finset.card_le_card i13
  have k5 := Finset.card_le_card i23
  have hsub : P1 ∪ P2 ∪ P3 ⊆ X := Finset.union_subset (Finset.union_subset hP1 hP2) hP3
  have k6 := Finset.card_le_card hsub
  omega

/-- For good tuples, `#{idx ∈ [ℓ]^6 : XOR = 0} ≤ 15 ℓ³`. -/
lemma count6_le {ℓ : ℕ} (s : Fin ℓ → Cube n) (hs : IsGood s) :
    (Finset.univ.filter fun idx : Fin (2 * 3) → Fin ℓ => xorSum s idx = zeroC n).card ≤
      15 * ℓ ^ 3 := by
  refine le_trans ?_ (numTriv_six ℓ)
  unfold numTriv
  apply Finset.card_le_card
  intro idx hidx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
  exact hs 3 (by simp) idx hidx

/-- The quadratic-form lower bound: `2^{-n} ∑_y γ_y (1/2 + κγ_y/2 − κ²γ_y²/4) ≥ 1/2 + (3κ/2)(1 − 1/ℓ) − 15κ²/4`. -/
lemma moment_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (s : Fin ℓ → Cube n) (hs : IsGood s) (κ : ℝ)
    (hκ0 : 0 ≤ κ) :
    1 / 2 + κ / 2 * (3 - 3 / (ℓ : ℝ)) - κ ^ 2 / 4 * 15 ≤
      (1 / (2 : ℝ) ^ n) * ∑ y : Cube n, gammaS s y *
        (1 / 2 + κ / 2 * gammaS s y - κ ^ 2 / 4 * gammaS s y ^ 2) := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have m1 := moment_eq s 1
  have m2 := moment_eq s 2
  have m3 := moment_eq s 3
  have c2 : (ℓ : ℝ) ≤ ((Finset.univ.filter fun idx : Fin (2 * 1) → Fin ℓ =>
      xorSum s idx = zeroC n).card : ℝ) := by exact_mod_cast count2_ge s
  have c4 : 3 * (ℓ : ℝ) ^ 2 ≤ ((Finset.univ.filter fun idx : Fin (2 * 2) → Fin ℓ =>
      xorSum s idx = zeroC n).card : ℝ) + 3 * ℓ := by exact_mod_cast count4_ge s
  have c6 : ((Finset.univ.filter fun idx : Fin (2 * 3) → Fin ℓ =>
      xorSum s idx = zeroC n).card : ℝ) ≤ 15 * (ℓ : ℝ) ^ 3 := by exact_mod_cast count6_le s hs
  set C2 := ((Finset.univ.filter fun idx : Fin (2 * 1) → Fin ℓ =>
      xorSum s idx = zeroC n).card : ℝ)
  set C4 := ((Finset.univ.filter fun idx : Fin (2 * 2) → Fin ℓ =>
      xorSum s idx = zeroC n).card : ℝ)
  set C6 := ((Finset.univ.filter fun idx : Fin (2 * 3) → Fin ℓ =>
      xorSum s idx = zeroC n).card : ℝ)
  have hsplit : (1 / (2 : ℝ) ^ n) * ∑ y : Cube n, gammaS s y *
        (1 / 2 + κ / 2 * gammaS s y - κ ^ 2 / 4 * gammaS s y ^ 2) =
      1 / 2 * ((1 / (2 : ℝ) ^ n) * ∑ y : Cube n, gammaS s y ^ 1) +
        κ / 2 * ((1 / (2 : ℝ) ^ n) * ∑ y : Cube n, gammaS s y ^ 2) -
        κ ^ 2 / 4 * ((1 / (2 : ℝ) ^ n) * ∑ y : Cube n, gammaS s y ^ 3) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hsplit, m1, m2, m3]
  have e1 : (1 / (ℓ : ℝ)) ^ 1 * C2 ≥ 1 := by
    rw [pow_one, ge_iff_le, one_div, inv_mul_eq_div, le_div_iff₀ hℓpos]
    linarith
  have e2 : (1 / (ℓ : ℝ)) ^ 2 * C4 ≥ 3 - 3 / ℓ := by
    rw [ge_iff_le, div_pow, one_pow, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have : (3 - 3 / (ℓ : ℝ)) * (ℓ : ℝ) ^ 2 = 3 * ℓ ^ 2 - 3 * ℓ := by
      field_simp
    rw [this]
    linarith
  have e3 : (1 / (ℓ : ℝ)) ^ 3 * C6 ≤ 15 := by
    rw [div_pow, one_pow, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  nlinarith [sq_nonneg κ]


/-- Entries of `H Diag(d) H`. -/
lemma HDH_apply (d : Cube n → ℝ) (x x' : Cube n) :
    (QMAQCMASpecForr.hadamard n * Matrix.diagonal (fun y => (d y : ℂ)) *
      QMAQCMASpecForr.hadamard n) x x' =
      (((1 / (2 : ℝ) ^ n) * ∑ y, chi x y * chi x' y * d y : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hs : ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) =
      (((2 : ℝ) ^ n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h2n.le]
  have hs0 : ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  simp only [QMAQCMASpecForr.hadamard, sgnC, chi]
  rw [dotC_comm x y]
  have key : ∀ (u v : ℂ), ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * u * (d y : ℂ) *
      (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * v) =
      (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹ * (u * v * (d y : ℂ)) := by
    intro u v
    rw [← hs, mul_inv]
    ring
  rw [key]
  push_cast
  split_ifs <;> push_cast <;> ring

lemma chi_pair {ℓ : ℕ} (s : Fin ℓ → Cube n) (a b : Fin ℓ) (y : Cube n) :
    ∏ j, chi (s ((![a, b] : Fin 2 → Fin ℓ) j)) y = chi (s a) y * chi (s b) y := by
  rw [Fin.prod_univ_two]
  rfl

lemma chi_quad {ℓ : ℕ} (s : Fin ℓ → Cube n) (a b i j : Fin ℓ) (y : Cube n) :
    ∏ p, chi (s ((![a, b, i, j] : Fin 4 → Fin ℓ) p)) y =
      chi (s a) y * chi (s b) y * (chi (s i) y * chi (s j) y) := by
  rw [Fin.prod_univ_four]
  show chi (s a) y * chi (s b) y * chi (s i) y * chi (s j) y = _
  ring

lemma trivial_pair_ne {ℓ : ℕ} (a b : Fin ℓ) (hab : a ≠ b) :
    ¬ TrivialIdx (![a, b] : Fin 2 → Fin ℓ) := by
  intro h
  have ha := h a
  rw [card_vec2] at ha
  simp only [if_true, show b ≠ a from fun h' => hab h'.symm, if_false] at ha
  exact Nat.not_even_one ha

lemma trivial_quad_ne {ℓ : ℕ} (a b i j : Fin ℓ) (hab : a ≠ b)
    (h : TrivialIdx (![a, b, i, j] : Fin 4 → Fin ℓ)) :
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  have ha := h a
  have hb := h b
  rw [card_vec4, Nat.even_iff] at ha hb
  have hba : b ≠ a := fun h' => hab h'.symm
  simp only [if_true, hab, hba, if_false] at ha hb
  by_cases hia : i = a <;> by_cases hja : j = a <;> by_cases hib : i = b <;> by_cases hjb : j = b <;>
    simp only [hia, hja, hib, hjb, hab, hba, if_true, if_false] at ha hb <;> first | omega | tauto

lemma trivial_quad_eq {ℓ : ℕ} (a i j : Fin ℓ)
    (h : TrivialIdx (![a, a, i, j] : Fin 4 → Fin ℓ)) : i = j := by
  have hi := h i
  rw [card_vec4, Nat.even_iff] at hi
  by_contra hij
  have hji : j ≠ i := fun h' => hij h'.symm
  by_cases hai : a = i <;> simp only [hai, hji, if_true, if_false] at hi <;> omega


open scoped Matrix.Norms.L2Operator

lemma opNorm_eq {m k : Type} [Fintype m] [Fintype k] [DecidableEq k] (A : Matrix m k ℂ) :
    QMAQCMASpecForr.opNorm A = ‖A‖ := rfl

/-- A matrix whose entries are bounded by `ε` has operator norm at most `(#index) · ε`. -/
lemma norm_le_card_mul {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ i j, ‖A i j‖ ≤ ε) : ‖A‖ ≤ (Fintype.card m : ℝ) * ε := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hx : ∀ j, 0 ≤ ‖x j‖ := fun j => norm_nonneg _
  set y := ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := m)).trans
    LinearMap.toContinuousLinearMap A) x with hy
  have hyi : ∀ i, y i = ∑ j, A i j * x j := by
    intro i
    rfl
  have hbound : ∀ i, ‖y i‖ ≤ ε * ∑ j, ‖x j‖ := by
    intro i
    rw [hyi, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h i j) (hx j)
  have hcs : (∑ j, ‖x j‖) ^ 2 ≤ (Fintype.card m : ℝ) * ∑ j, ‖x j‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset m)) (f := fun j => ‖x j‖)
    simpa using this
  have hsq : ‖y‖ ^ 2 ≤ ((Fintype.card m : ℝ) * ε * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : m, (ε * ∑ j, ‖x j‖) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have := hbound i
          have h0 := norm_nonneg (y i)
          nlinarith
      _ = (Fintype.card m : ℝ) * (ε ^ 2 * (∑ j, ‖x j‖) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ (Fintype.card m : ℝ) * (ε ^ 2 * ((Fintype.card m : ℝ) * ∑ j, ‖x j‖ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((Fintype.card m : ℝ) * ε) ^ 2 * ∑ j, ‖x j‖ ^ 2 := by ring
  have h1 : 0 ≤ (Fintype.card m : ℝ) * ε * ‖x‖ := by positivity
  nlinarith [norm_nonneg y, sq_nonneg (‖y‖ - (Fintype.card m : ℝ) * ε * ‖x‖)]

/-- Entries of `B^S` on `S`, through the XOR counts. -/
lemma BS_entry {ℓ : ℕ} (s : Fin ℓ → Cube n) (κ : ℝ) (a b : Fin ℓ) :
    (1 / (2 : ℝ) ^ n) * ∑ y, chi (s a) y * chi (s b) y * (1 / 2 + κ / 2 * gammaS s y) =
      1 / 2 * (if xorSum s (![a, b] : Fin 2 → Fin ℓ) = zeroC n then 1 else 0) +
        κ / 2 * (1 / (ℓ : ℝ)) * ∑ i, ∑ j,
          (if xorSum s (![a, b, i, j] : Fin 4 → Fin ℓ) = zeroC n then (1 : ℝ) else 0) := by
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have e1 : ∑ y, chi (s a) y * chi (s b) y =
      (if xorSum s (![a, b] : Fin 2 → Fin ℓ) = zeroC n then (1 : ℝ) else 0) * (2 : ℝ) ^ n := by
    rw [ite_mul, one_mul, zero_mul, ← sum_chi_xorSum]
    apply Finset.sum_congr rfl
    intro y _
    rw [chi_pair]
  have e2 : ∀ i j, ∑ y, chi (s a) y * chi (s b) y * (chi (s i) y * chi (s j) y) =
      (if xorSum s (![a, b, i, j] : Fin 4 → Fin ℓ) = zeroC n then (1 : ℝ) else 0) *
        (2 : ℝ) ^ n := by
    intro i j
    rw [ite_mul, one_mul, zero_mul, ← sum_chi_xorSum]
    apply Finset.sum_congr rfl
    intro y _
    rw [chi_quad]
  have hexp : ∀ y, chi (s a) y * chi (s b) y * (1 / 2 + κ / 2 * gammaS s y) =
      1 / 2 * (chi (s a) y * chi (s b) y) + κ / 2 * (1 / (ℓ : ℝ)) *
        ∑ i, ∑ j, chi (s a) y * chi (s b) y * (chi (s i) y * chi (s j) y) := by
    intro y
    have hg : gammaS s y = (1 / (ℓ : ℝ)) * ∑ i, ∑ j, chi (s i) y * chi (s j) y := by
      rw [gammaS_eq, sq, Finset.sum_mul_sum]
    rw [hg]
    have hs : chi (s a) y * chi (s b) y * ∑ i, ∑ j, chi (s i) y * chi (s j) y =
        ∑ i, ∑ j, chi (s a) y * chi (s b) y * (chi (s i) y * chi (s j) y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    rw [← hs]
    ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e1]
  have hswap : ∑ y : Cube n, ∑ i, ∑ j, chi (s a) y * chi (s b) y * (chi (s i) y * chi (s j) y) =
      ∑ i, ∑ j, ∑ y : Cube n, chi (s a) y * chi (s b) y * (chi (s i) y * chi (s j) y) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [hswap]
  simp_rw [e2]
  have hpull : ∑ i : Fin ℓ, ∑ j : Fin ℓ,
      (if xorSum s (![a, b, i, j] : Fin 4 → Fin ℓ) = zeroC n then (1 : ℝ) else 0) * (2 : ℝ) ^ n =
      (∑ i : Fin ℓ, ∑ j : Fin ℓ,
        (if xorSum s (![a, b, i, j] : Fin 4 → Fin ℓ) = zeroC n then (1 : ℝ) else 0)) *
          (2 : ℝ) ^ n := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  rw [hpull]
  field_simp


lemma good_quad_trivial {ℓ : ℕ} (s : Fin ℓ → Cube n) (hs : IsGood s) (a b i j : Fin ℓ)
    (h : xorSum s (![a, b, i, j] : Fin 4 → Fin ℓ) = zeroC n) :
    TrivialIdx (![a, b, i, j] : Fin 4 → Fin ℓ) :=
  hs 2 (by simp) (![a, b, i, j] : Fin 4 → Fin ℓ) h

lemma BS_entry_bounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (s : Fin ℓ → Cube n) (hs : IsGood s) (κ : ℝ)
    (hκ0 : 0 ≤ κ) (a b : Fin ℓ) :
    0 ≤ (1 / (2 : ℝ) ^ n) * ∑ y, chi (s a) y * chi (s b) y * (1 / 2 + κ / 2 * gammaS s y) ∧
    (a = b → (1 / (2 : ℝ) ^ n) * ∑ y, chi (s a) y * chi (s b) y * (1 / 2 + κ / 2 * gammaS s y)
      ≤ 1 / 2 + κ / 2) ∧
    (a ≠ b → (1 / (2 : ℝ) ^ n) * ∑ y, chi (s a) y * chi (s b) y * (1 / 2 + κ / 2 * gammaS s y)
      ≤ κ / ℓ) := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [BS_entry]
  set I2 := (if xorSum s (![a, b] : Fin 2 → Fin ℓ) = zeroC n then (1 : ℝ) else 0) with hI2
  set S4 := ∑ i, ∑ j,
    (if xorSum s (![a, b, i, j] : Fin 4 → Fin ℓ) = zeroC n then (1 : ℝ) else 0) with hS4
  have hI2' : 0 ≤ I2 ∧ I2 ≤ 1 := by
    rw [hI2]
    split_ifs <;> norm_num
  have hS4' : 0 ≤ S4 := by
    rw [hS4]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    split_ifs <;> norm_num
  refine ⟨by positivity, ?_, ?_⟩
  · rintro rfl
    have hS : S4 ≤ ℓ := by
      calc S4 ≤ ∑ i : Fin ℓ, ∑ j : Fin ℓ, (if i = j then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum
            intro i _
            apply Finset.sum_le_sum
            intro j _
            split_ifs with h1 h2
            · exact le_refl _
            · exact absurd (trivial_quad_eq a i j (good_quad_trivial s hs a a i j h1)) h2
            · norm_num
            · exact le_refl _
        _ = ℓ := by simp
    have : κ / 2 * (1 / (ℓ : ℝ)) * S4 ≤ κ / 2 := by
      rw [mul_assoc]
      have h1 : 1 / (ℓ : ℝ) * S4 ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ hℓpos]
        linarith
      nlinarith
    linarith [hI2'.2]
  · intro hab
    have hI : I2 = 0 := by
      rw [hI2, if_neg]
      intro h
      exact trivial_pair_ne a b hab (hs 1 (by simp) (![a, b] : Fin 2 → Fin ℓ) h)
    have hS : S4 ≤ 2 := by
      rw [hS4, ← Fintype.sum_prod_type' (f := fun i j =>
        if xorSum s (![a, b, i, j] : Fin 4 → Fin ℓ) = zeroC n then (1 : ℝ) else 0),
        Finset.sum_boole]
      have hsub : (Finset.univ.filter fun p : Fin ℓ × Fin ℓ =>
          xorSum s (![a, b, p.1, p.2] : Fin 4 → Fin ℓ) = zeroC n) ⊆ {(a, b), (b, a)} := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases trivial_quad_ne a b p.1 p.2 hab (good_quad_trivial s hs a b p.1 p.2 hp) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [Prod.ext_iff, h1, h2]
        · simp [Prod.ext_iff, h1, h2]
      have h3 := Finset.card_le_card hsub
      have h4 : ({(a, b), (b, a)} : Finset (Fin ℓ × Fin ℓ)).card ≤ 2 := Finset.card_le_two
      exact_mod_cast h3.trans h4
    rw [hI]
    have h1 : 1 / (ℓ : ℝ) * S4 ≤ 2 / ℓ := by
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hS hℓpos.le
    calc 1 / 2 * 0 + κ / 2 * (1 / (ℓ : ℝ)) * S4 = κ / 2 * (1 / (ℓ : ℝ) * S4) := by ring
      _ ≤ κ / 2 * (2 / ℓ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = κ / ℓ := by ring


lemma mem_elems_iff {ℓ : ℕ} (s : Fin ℓ → Cube n) (x : Cube n) : x ∈ elems s ↔ ∃ a, s a = x := by
  unfold elems
  simp

/-- The operator norm of `B^S_[Δ]` for good `S` and `Δ ⊆ S`. -/
lemma BS_norm_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (s : Fin ℓ → Cube n) (hs : IsGood s) (κ : ℝ)
    (hκ0 : 0 ≤ κ) (Δ : Finset (Cube n)) (hΔ : Δ ⊆ elems s) :
    QMAQCMASpecForr.opNorm (principal (BS κ s) Δ) ≤ (1 / 2 + κ / 2) + (Δ.card : ℝ) * (κ / ℓ) := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [opNorm_eq]
  set M := principal (BS κ s) Δ with hM
  have hentry : ∀ p q : ↥Δ, ∃ a b : Fin ℓ, s a = p.1 ∧ s b = q.1 ∧
      M p q = (((1 / (2 : ℝ) ^ n) * ∑ y, chi (s a) y * chi (s b) y *
        (1 / 2 + κ / 2 * gammaS s y) : ℝ) : ℂ) := by
    intro p q
    obtain ⟨a, ha⟩ := (mem_elems_iff s p.1).mp (hΔ p.2)
    obtain ⟨b, hb⟩ := (mem_elems_iff s q.1).mp (hΔ q.2)
    refine ⟨a, b, ha, hb, ?_⟩
    simp only [hM, principal, Matrix.submatrix_apply, BS]
    rw [HDH_apply, ha, hb]
  set Dg : Matrix ↥Δ ↥Δ ℂ := Matrix.diagonal (fun p => M p p) with hDg
  have hsplit : M = Dg + (M - Dg) := by abel
  calc ‖M‖ = ‖Dg + (M - Dg)‖ := by rw [← hsplit]
    _ ≤ ‖Dg‖ + ‖M - Dg‖ := norm_add_le _ _
    _ ≤ (1 / 2 + κ / 2) + (Δ.card : ℝ) * (κ / ℓ) := by
        apply add_le_add
        · rw [hDg, Matrix.l2_opNorm_diagonal]
          apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
          intro p
          obtain ⟨a, b, ha, hb, he⟩ := hentry p p
          have hab : a = b := good_injective s hs (ha.trans hb.symm)
          have hbd := BS_entry_bounds hℓ s hs κ hκ0 a b
          rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbd.1]
          exact hbd.2.1 hab
        · have := norm_le_card_mul (M - Dg) (κ / ℓ) (by positivity) (by
            intro p q
            simp only [Matrix.sub_apply, hDg, Matrix.diagonal_apply]
            split_ifs with hpq
            · subst hpq
              simp only [sub_self, norm_zero]
              positivity
            · rw [sub_zero]
              obtain ⟨a, b, ha, hb, he⟩ := hentry p q
              have hab : a ≠ b := by
                intro h
                apply hpq
                apply Subtype.ext
                rw [← ha, ← hb, h]
              have hbd := BS_entry_bounds hℓ s hs κ hκ0 a b
              rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbd.1]
              exact hbd.2.2 hab)
          rwa [Fintype.card_coe] at this

/-- `λ_max` is at least the Rayleigh quotient of any unit vector. -/
lemma lamMax_ge {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (ψ : ι → ℂ)
    (hψ : vnorm ψ = 1) : (star ψ ⬝ᵥ (M *ᵥ ψ)).re ≤ lamMax M := by
  unfold lamMax
  refine le_ciSup (f := fun φ : {φ : ι → ℂ // vnorm φ = 1} => (star φ.1 ⬝ᵥ (M *ᵥ φ.1)).re)
    ?_ ⟨ψ, hψ⟩
  refine ⟨∑ i, ∑ j, ‖M i j‖, ?_⟩
  rintro _ ⟨φ, rfl⟩
  have hφ : ∀ i, ‖φ.1 i‖ ≤ 1 := by
    intro i
    have h1 : ∑ j, ‖φ.1 j‖ ^ 2 = 1 := by
      have := φ.2
      unfold vnorm at this
      rwa [Real.sqrt_eq_one] at this
    have h2 : ‖φ.1 i‖ ^ 2 ≤ 1 := by
      calc ‖φ.1 i‖ ^ 2 ≤ ∑ j, ‖φ.1 j‖ ^ 2 :=
            Finset.single_le_sum (f := fun j => ‖φ.1 j‖ ^ 2) (fun j _ => by positivity)
              (Finset.mem_univ i)
        _ = 1 := h1
    nlinarith [norm_nonneg (φ.1 i)]
  show (star φ.1 ⬝ᵥ (M *ᵥ φ.1)).re ≤ ∑ i, ∑ j, ‖M i j‖
  calc (star φ.1 ⬝ᵥ (M *ᵥ φ.1)).re ≤ ‖star φ.1 ⬝ᵥ (M *ᵥ φ.1)‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖M i j‖ := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_star]
      calc ‖φ.1 i‖ * ‖∑ j, M i j * φ.1 j‖ ≤ 1 * ∑ j, ‖M i j‖ := by
            apply mul_le_mul (hφ i) _ (norm_nonneg _) zero_le_one
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_mul]
            calc ‖M i j‖ * ‖φ.1 j‖ ≤ ‖M i j‖ * 1 :=
                  mul_le_mul_of_nonneg_left (hφ j) (norm_nonneg _)
              _ = ‖M i j‖ := mul_one _
        _ = ∑ j, ‖M i j‖ := one_mul _

/-- The Rayleigh quotient of `A^S_[S]` at the uniform superposition over a good `S`. -/
lemma AS_quad_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (s : Fin ℓ → Cube n) (hs : IsGood s) (κ : ℝ) :
    (1 / (2 : ℝ) ^ n) * ∑ y : Cube n, gammaS s y *
        (1 / 2 + κ / 2 * gammaS s y - κ ^ 2 / 4 * gammaS s y ^ 2) ≤
      lamMax (principal (AS κ s) (elems s)) := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hinj := good_injective s hs
  have hcard : (elems s).card = ℓ := by
    unfold elems
    rw [Finset.card_image_of_injective _ hinj]
    simp
  set c : ℝ := (Real.sqrt ℓ)⁻¹ with hc
  have hc2 : c ^ 2 = 1 / ℓ := by
    rw [hc, inv_pow, Real.sq_sqrt hℓpos.le, one_div]
  set ψ : ↥(elems s) → ℂ := fun _ => (c : ℂ) with hψdef
  have hψ : vnorm ψ = 1 := by
    unfold vnorm
    simp only [hψdef, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, hcard, nsmul_eq_mul, hc2]
    rw [mul_one_div_cancel hℓpos.ne', Real.sqrt_one]
  refine le_trans (le_of_eq ?_) (lamMax_ge _ ψ hψ)
  set d : Cube n → ℝ := fun y => 1 / 2 + κ / 2 * gammaS s y - κ ^ 2 / 4 * gammaS s y ^ 2 with hd
  have hentry : ∀ p q : ↥(elems s), principal (AS κ s) (elems s) p q =
      (((1 / (2 : ℝ) ^ n) * ∑ y, chi p.1 y * chi q.1 y * d y : ℝ) : ℂ) := by
    intro p q
    simp only [principal, Matrix.submatrix_apply, AS]
    rw [HDH_apply]
  have hq : star ψ ⬝ᵥ (principal (AS κ s) (elems s) *ᵥ ψ) =
      (((c ^ 2) * ∑ p : ↥(elems s), ∑ q : ↥(elems s),
        ((1 / (2 : ℝ) ^ n) * ∑ y, chi p.1 y * chi q.1 y * d y) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, hψdef, Pi.star_apply, hentry]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hq, Complex.ofReal_re]
  -- reindex the double sum by the tuple indices
  have hre : ∀ f : Cube n → Cube n → ℝ, ∑ p : ↥(elems s), ∑ q : ↥(elems s), f p.1 q.1 =
      ∑ a : Fin ℓ, ∑ b : Fin ℓ, f (s a) (s b) := by
    intro f
    rw [Finset.sum_coe_sort (elems s) (fun x => ∑ q : ↥(elems s), f x q.1)]
    unfold elems
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_coe_sort (Finset.univ.image s) (fun x' => f (s a) x'),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  rw [hre (fun x x' => (1 / (2 : ℝ) ^ n) * ∑ y, chi x y * chi x' y * d y)]
  have hinner : ∀ y, ∑ a : Fin ℓ, ∑ b : Fin ℓ, chi (s a) y * chi (s b) y * d y =
      d y * (∑ a, chi (s a) y) ^ 2 := by
    intro y
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hswap : ∑ a : Fin ℓ, ∑ b : Fin ℓ, (1 / (2 : ℝ) ^ n) * ∑ y, chi (s a) y * chi (s b) y * d y =
      (1 / (2 : ℝ) ^ n) * ∑ y, d y * (∑ a, chi (s a) y) ^ 2 := by
    have h1 : ∑ a : Fin ℓ, ∑ b : Fin ℓ, (1 / (2 : ℝ) ^ n) * ∑ y, chi (s a) y * chi (s b) y * d y =
        (1 / (2 : ℝ) ^ n) * ∑ a : Fin ℓ, ∑ b : Fin ℓ, ∑ y, chi (s a) y * chi (s b) y * d y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    rw [h1]
    congr 1
    have h2 : ∑ a : Fin ℓ, ∑ b : Fin ℓ, ∑ y, chi (s a) y * chi (s b) y * d y =
        ∑ y, ∑ a : Fin ℓ, ∑ b : Fin ℓ, chi (s a) y * chi (s b) y * d y := by
      calc ∑ a : Fin ℓ, ∑ b : Fin ℓ, ∑ y, chi (s a) y * chi (s b) y * d y
          = ∑ a : Fin ℓ, ∑ y, ∑ b : Fin ℓ, chi (s a) y * chi (s b) y * d y :=
            Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
        _ = ∑ y, ∑ a : Fin ℓ, ∑ b : Fin ℓ, chi (s a) y * chi (s b) y * d y := Finset.sum_comm
    rw [h2]
    exact Finset.sum_congr rfl (fun y _ => hinner y)
  rw [hswap]
  have hsq : ∀ y, (∑ a, chi (s a) y) ^ 2 = ℓ * gammaS s y := by
    intro y
    rw [gammaS_eq]
    field_simp
  simp_rw [hsq]
  rw [hc2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [hd]
  field_simp


/-- Compressing by a coordinate projector does not change the operator norm of the principal
submatrix. -/
lemma norm_compress (Δ : Finset (Cube n)) (M : Matrix (Cube n) (Cube n) ℂ) :
    ‖proj Δ * M * proj Δ‖ = ‖principal M Δ‖ := by
  set E : Matrix (Cube n) ↥Δ ℂ := fun x p => if x = p.1 then 1 else 0 with hE
  have sumE : ∀ (x : Cube n) (v : ↥Δ → ℂ), ∑ p, E x p * v p = if hx : x ∈ Δ then v ⟨x, hx⟩ else 0 := by
    intro x v
    split_ifs with hx
    · rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp [hE]
      · intro p _ hp
        have : x ≠ p.1 := fun h => hp (Subtype.ext h.symm)
        simp [hE, this]
      · simp
    · apply Finset.sum_eq_zero
      intro p _
      have : x ≠ p.1 := fun h => hx (h ▸ p.2)
      simp [hE, this]
  have hEE : Eᴴ * E = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single p.1]
    · rw [Matrix.conjTranspose_apply]
      simp only [hE, if_true, star_one, one_mul]
      by_cases hpq : p = q
      · simp [hpq]
      · have : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
        simp [this, hpq]
    · intro x _ hx
      rw [Matrix.conjTranspose_apply]
      simp [hE, hx]
    · simp
  have hcomp : E * principal M Δ * Eᴴ = proj Δ * M * proj Δ := by
    ext x x'
    rw [Matrix.mul_apply]
    simp only [proj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have h1 : ∀ q : ↥Δ, (E * principal M Δ) x q = if hx : x ∈ Δ then M x q.1 else 0 := by
      intro q
      rw [Matrix.mul_apply, sumE x (fun p => principal M Δ p q)]
      simp [principal]
    simp only [h1, Matrix.conjTranspose_apply]
    have h2 : ∀ q : ↥Δ, star (E x' q) = E x' q := by
      intro q
      simp only [hE]
      split_ifs <;> simp
    simp only [h2]
    have h3 : ∑ q : ↥Δ, (if hx : x ∈ Δ then M x q.1 else 0) * E x' q =
        ∑ q : ↥Δ, E x' q * (if hx : x ∈ Δ then M x q.1 else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [h3, sumE x' (fun q => if hx : x ∈ Δ then M x q.1 else 0)]
    by_cases hx : x ∈ Δ <;> by_cases hx' : x' ∈ Δ <;> simp [hx, hx']
  have hback : principal M Δ = Eᴴ * (E * principal M Δ * Eᴴ) * E := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEE, Matrix.one_mul, Matrix.mul_assoc, hEE,
      Matrix.mul_one]
  have hone : ‖(1 : Matrix ↥Δ ↥Δ ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simp
  have hEn : ‖E‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self E
    rw [hEE] at h
    nlinarith [norm_nonneg E]
  have hEn' : ‖Eᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hEn
  rw [← hcomp]
  apply le_antisymm
  · calc ‖E * principal M Δ * Eᴴ‖ ≤ ‖E * principal M Δ‖ * ‖Eᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖E‖ * ‖principal M Δ‖ * ‖Eᴴ‖ := by
          apply mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ 1 * ‖principal M Δ‖ * 1 := by
          apply mul_le_mul _ hEn' (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hEn (norm_nonneg _)
      _ = ‖principal M Δ‖ := by ring
  · calc ‖principal M Δ‖ = ‖Eᴴ * (E * principal M Δ * Eᴴ) * E‖ := by rw [← hback]
      _ ≤ ‖Eᴴ * (E * principal M Δ * Eᴴ)‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Eᴴ‖ * ‖E * principal M Δ * Eᴴ‖ * ‖E‖ := by
          apply mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ 1 * ‖E * principal M Δ * Eᴴ‖ * 1 := by
          apply mul_le_mul _ hEn (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hEn' (norm_nonneg _)
      _ = ‖E * principal M Δ * Eᴴ‖ := by ring

/-- `SF(Δ, U) = ‖M^{S,U}_[Δ]‖`. -/
lemma SF_eq (Δ U : Finset (Cube n)) : SF Δ U = QMAQCMASpecForr.opNorm (principal (HUH U) Δ) := by
  unfold SF
  rw [opNorm_eq, opNorm_eq]
  set H := QMAQCMASpecForr.hadamard n with hHdef
  have hHe : ∀ x y, H x y = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi y x : ℝ) : ℂ) := by
    intro x y
    simp only [hHdef, QMAQCMASpecForr.hadamard, sgnC, chi]
    push_cast
    split_ifs <;> push_cast <;> ring
  have hH : Hᴴ = H := by
    ext x y
    rw [Matrix.conjTranspose_apply, hHe, hHe, Complex.star_def, Complex.conj_ofReal]
    simp only [chi, dotC_comm x y]
  have hP : ∀ S : Finset (Cube n), (proj S)ᴴ = proj S := by
    intro S
    ext x y
    simp only [proj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      split_ifs <;> simp
    · have : y ≠ x := fun h => hxy h.symm
      simp [hxy, this]
  have hPP : proj U * proj U = proj U := by
    simp only [proj, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  set X := proj U * H * proj Δ with hX
  have hXX : Xᴴ * X = proj Δ * HUH U * proj Δ := by
    rw [hX, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH, hP, hP]
    unfold HUH
    rw [← hHdef]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (proj U) (proj U), hPP]
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hXX, norm_compress]


lemma sum_prod_ite {Y : Type} [Fintype Y] [DecidableEq Y] (f g : Y → ℝ) :
    ∑ U : Finset Y, ∏ y, (if y ∈ U then f y else g y) = ∏ y, (f y + g y) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.prod_ite]
  congr 1
  · congr 1
    ext y
    simp
  · congr 1
    ext y
    simp

lemma pIn_bounds {ℓ : ℕ} (κ : ℝ) (hκ0 : 0 ≤ κ) (s : Fin ℓ → Cube n) (y : Cube n) :
    0 ≤ pIn κ s y ∧ pIn κ s y ≤ 1 := by
  have hγ : 0 ≤ gammaS s y := by
    unfold gammaS
    positivity
  unfold pIn
  have h1 : Real.exp (-κ * gammaS s y) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have h2 := Real.exp_pos (-κ * gammaS s y)
  constructor <;> linarith

lemma uWeight_nonneg {ℓ : ℕ} (κ : ℝ) (hκ0 : 0 ≤ κ) (s : Fin ℓ → Cube n) (U : Finset (Cube n)) :
    0 ≤ uWeight κ s U := by
  unfold uWeight
  apply Finset.prod_nonneg
  intro y _
  have := pIn_bounds κ hκ0 s y
  split_ifs <;> linarith [this.1, this.2]

lemma sum_uWeight {ℓ : ℕ} (κ : ℝ) (s : Fin ℓ → Cube n) :
    ∑ U : Finset (Cube n), uWeight κ s U = 1 := by
  unfold uWeight
  rw [sum_prod_ite]
  simp

/-- The deterministic part: good `S` and `U` outside the exceptional event of Claim 7.7 give a
strong yes instance. -/
lemma strong_of_good {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (κ ρ v : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (s : Fin ℓ → Cube n) (hs : IsGood s) (U : Finset (Cube n))
    (hU : QMAQCMASpecForr.opNorm (MS κ s) - ρ ≤ QMAQCMASpecForr.opNorm (MSU s U) ∧
      ∀ Δ : Finset (Cube n), Δ ⊆ elems s →
        QMAQCMASpecForr.opNorm (principal (HUH U) Δ) ≤
          QMAQCMASpecForr.opNorm (principal (MSfull κ s) Δ) + ρ) :
    IsStrongYes ((1 + κ) / 2 + v / ℓ + ρ) ((1 + 3 * κ) / 2 - 15 * κ ^ 2 / 4 - 5 * κ / ℓ - ρ) v
      (elems s) U := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  constructor
  · rw [SF_eq]
    have h78 := claim_7_8 n ℓ hℓ κ hκ0 hκ1 s (elems s)
    have hq := AS_quad_ge hℓ s hs κ
    have hm := moment_bound hℓ s hs κ hκ0
    have hMSU : QMAQCMASpecForr.opNorm (principal (HUH U) (elems s)) =
        QMAQCMASpecForr.opNorm (MSU s U) := rfl
    have hMS : QMAQCMASpecForr.opNorm (MS κ s) =
        QMAQCMASpecForr.opNorm (principal (MSfull κ s) (elems s)) := rfl
    have hk : 5 * κ / ℓ ≥ κ / 2 * (3 / ℓ) := by
      rw [ge_iff_le, div_mul_div_comm, div_le_div_iff₀ (by positivity) hℓpos]
      nlinarith
    rw [hMSU]
    have := hU.1
    rw [hMS] at this
    have h2 : κ / 2 * (3 - 3 / (ℓ : ℝ)) = 3 * κ / 2 - κ / 2 * (3 / ℓ) := by ring
    linarith [h78.2.2.1]
  · intro Δ hΔ hcard
    rw [SF_eq]
    have h78 := claim_7_8 n ℓ hℓ κ hκ0 hκ1 s Δ
    have hb := BS_norm_le hℓ s hs κ hκ0 Δ hΔ
    have h1 := hU.2 Δ hΔ
    have hc : (Δ.card : ℝ) * (κ / ℓ) ≤ v / ℓ := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hℓpos]
      have : (Δ.card : ℝ) * κ ≤ Δ.card := by
        have := (Nat.cast_nonneg Δ.card : (0 : ℝ) ≤ Δ.card)
        nlinarith
      linarith
    linarith [h78.2.2.2]

/-- Part (i) of Lemma 7.3. -/
lemma part_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (κ ρ v : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hρ : 0 ≤ ρ) :
    strongProb κ (fun (s : Fin ℓ → Cube n) (U : Finset (Cube n)) => ¬ IsStrongYes
        ((1 + κ) / 2 + v / ℓ + ρ) ((1 + 3 * κ) / 2 - 15 * κ ^ 2 / 4 - 5 * κ / ℓ - ρ) v
          (elems s) U) ≤
      (ℓ : ℝ) ^ 6 / (2 : ℝ) ^ n +
        2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2))) := by
  set c := 2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2))) with hc
  have hc0 : 0 ≤ c := by positivity
  set E := fun (s : Fin ℓ → Cube n) (U : Finset (Cube n)) => ¬ IsStrongYes
    ((1 + κ) / 2 + v / ℓ + ρ) ((1 + 3 * κ) / 2 - 15 * κ ^ 2 / 4 - 5 * κ / ℓ - ρ) v
      (elems s) U with hE
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n * ℓ) := by positivity
  -- per tuple
  have hper : ∀ s : Fin ℓ → Cube n,
      (∑ U : Finset (Cube n), if E s U then uWeight κ s U else 0) ≤
        if IsGood s then c else 1 := by
    intro s
    split_ifs with hs
    · calc (∑ U : Finset (Cube n), if E s U then uWeight κ s U else 0)
          ≤ uProb κ s (fun U => ¬ (QMAQCMASpecForr.opNorm (MS κ s) - ρ ≤
              QMAQCMASpecForr.opNorm (MSU s U) ∧
            ∀ Δ : Finset (Cube n), Δ ⊆ elems s →
              QMAQCMASpecForr.opNorm (principal (HUH U) Δ) ≤
                QMAQCMASpecForr.opNorm (principal (MSfull κ s) Δ) + ρ)) := by
            unfold uProb
            apply Finset.sum_le_sum
            intro U _
            split_ifs with h1 h2 h2
            · exact le_refl _
            · exfalso
              apply h1
              push Not at h2
              exact strong_of_good hℓ κ ρ v hκ0 hκ1 s hs U h2
            · exact uWeight_nonneg κ hκ0 s U
            · exact le_refl _
        _ ≤ c := claim_7_7 n ℓ hℓ κ hκ0 hκ1 ρ hρ s
    · calc (∑ U : Finset (Cube n), if E s U then uWeight κ s U else 0)
          ≤ ∑ U : Finset (Cube n), uWeight κ s U := by
            apply Finset.sum_le_sum
            intro U _
            split_ifs
            · exact le_refl _
            · exact uWeight_nonneg κ hκ0 s U
        _ = 1 := sum_uWeight κ s
  have h75 := claim_7_5 n ℓ hℓ
  unfold sProb at h75
  have h75' : 1 / (2 : ℝ) ^ (n * ℓ) *
      ((Finset.univ.filter fun s : Fin ℓ → Cube n => ¬ IsGood s).card : ℝ) ≤
        (ℓ : ℝ) ^ 6 / (2 : ℝ) ^ n := by
    convert h75 using 4
    ext s
    simp
  have hcardall : ((Finset.univ : Finset (Fin ℓ → Cube n)).card : ℝ) = (2 : ℝ) ^ (n * ℓ) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [← pow_mul]
  unfold strongProb strongWeight
  calc _ = ∑ s : Fin ℓ → Cube n, 1 / (2 : ℝ) ^ (n * ℓ) *
          (∑ U : Finset (Cube n), if E s U then uWeight κ s U else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro U _
        split_ifs <;> simp
    _ ≤ ∑ s : Fin ℓ → Cube n, 1 / (2 : ℝ) ^ (n * ℓ) * (if IsGood s then c else 1) := by
        apply Finset.sum_le_sum
        intro s _
        exact mul_le_mul_of_nonneg_left (hper s) (by positivity)
    _ ≤ ∑ s : Fin ℓ → Cube n, 1 / (2 : ℝ) ^ (n * ℓ) * (c + if IsGood s then 0 else 1) := by
        apply Finset.sum_le_sum
        intro s _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        split_ifs <;> linarith
    _ = 1 / (2 : ℝ) ^ (n * ℓ) * ((Finset.univ : Finset (Fin ℓ → Cube n)).card * c) +
          1 / (2 : ℝ) ^ (n * ℓ) *
            ((Finset.univ.filter fun s : Fin ℓ → Cube n => ¬ IsGood s).card : ℝ) := by
        rw [← Finset.mul_sum, ← mul_add]
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
          Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ c + (ℓ : ℝ) ^ 6 / (2 : ℝ) ^ n := by
        rw [hcardall]
        have : 1 / (2 : ℝ) ^ (n * ℓ) * ((2 : ℝ) ^ (n * ℓ) * c) = c := by
          field_simp
        rw [this]
        linarith
    _ = (ℓ : ℝ) ^ 6 / (2 : ℝ) ^ n + c := by ring

end Lemma73Proof

open Lemma73Proof

/-- **Lemma 7.3 (The strong yes property)** (arXiv:2511.09551v2, p. 33). -/
theorem solution (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (∀ κ ρ v : ℝ, 0 ≤ κ → κ ≤ 1 → 0 ≤ ρ →
      (1 + κ) / 2 + v / ℓ + ρ < (1 + 3 * κ) / 2 - 15 * κ ^ 2 / 4 - 5 * κ / ℓ - ρ →
      strongProb κ (fun (s : Fin ℓ → Cube n) (U : Finset (Cube n)) => ¬ IsStrongYes ((1 + κ) / 2 + v / ℓ + ρ)
          ((1 + 3 * κ) / 2 - 15 * κ ^ 2 / 4 - 5 * κ / ℓ - ρ) v (elems s) U) ≤
        (ℓ : ℝ) ^ 6 / (2 : ℝ) ^ n +
          2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2)))) ∧
    (500 ≤ ℓ → (ℓ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 6) →
      strongProb (1 / 10) (fun (s : Fin ℓ → Cube n) (U : Finset (Cube n)) =>
          ¬ IsStrongYes ((57 : ℝ) / 100) ((59 : ℝ) / 100) ((ℓ : ℝ) / 100) (elems s) U) ≤
        2 * (ℓ : ℝ) ^ 6 / (2 : ℝ) ^ n) := by
  refine ⟨fun κ ρ v hκ0 hκ1 hρ _ => part_one hℓ κ ρ v hκ0 hκ1 hρ, ?_⟩
  intro h500 hℓ6
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hℓ500 : (500 : ℝ) ≤ ℓ := by exact_mod_cast h500
  have h1 := part_one (n := n) hℓ (1 / 10) (1 / 100) ((ℓ : ℝ) / 100) (by norm_num) (by norm_num)
    (by norm_num)
  have ht1 : (1 + 1 / 10) / 2 + (ℓ : ℝ) / 100 / ℓ + 1 / 100 = (57 : ℝ) / 100 := by
    field_simp
    ring
  have ht2 : (59 : ℝ) / 100 ≤ (1 + 3 * (1 / 10)) / 2 - 15 * (1 / 10) ^ 2 / 4 - 5 * (1 / 10) / ℓ -
      1 / 100 := by
    have : 5 * (1 / 10 : ℝ) / ℓ ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hℓpos (by norm_num)]
      linarith
    linarith
  -- monotonicity of the event
  have hmono : strongProb (1 / 10) (fun (s : Fin ℓ → Cube n) (U : Finset (Cube n)) =>
        ¬ IsStrongYes ((57 : ℝ) / 100) ((59 : ℝ) / 100) ((ℓ : ℝ) / 100) (elems s) U) ≤
      strongProb (1 / 10) (fun (s : Fin ℓ → Cube n) (U : Finset (Cube n)) =>
        ¬ IsStrongYes ((1 + 1 / 10) / 2 + (ℓ : ℝ) / 100 / ℓ + 1 / 100)
          ((1 + 3 * (1 / 10)) / 2 - 15 * (1 / 10) ^ 2 / 4 - 5 * (1 / 10) / ℓ - 1 / 100)
          ((ℓ : ℝ) / 100) (elems s) U) := by
    unfold strongProb
    apply Finset.sum_le_sum
    intro s _
    apply Finset.sum_le_sum
    intro U _
    have hw : 0 ≤ strongWeight (1 / 10) s U := by
      unfold strongWeight
      exact mul_nonneg (by positivity) (uWeight_nonneg _ (by norm_num) s U)
    split_ifs with ha hb
    · exact le_refl _
    · exfalso
      apply ha
      push Not at hb
      obtain ⟨hb1, hb2⟩ := hb
      refine ⟨le_trans ht2 hb1, fun Δ hΔ hc => ?_⟩
      rw [← ht1]
      exact hb2 Δ hΔ hc
    · exact hw
    · exact le_refl _
  refine hmono.trans (h1.trans ?_)
  -- the exceptional probability of Claim 7.7 is at most `ℓ⁶/2^n`
  have hN : (ℓ : ℝ) ^ 6 ≤ (2 : ℝ) ^ n := by
    have h := pow_le_pow_left₀ hℓpos.le hℓ6 6
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 6)) 6, ← Real.rpow_mul (by norm_num)] at h
    rw [show (n : ℝ) / 6 * ((6 : ℕ) : ℝ) = (n : ℝ) by push_cast; ring, Real.rpow_natCast] at h
    exact h
  set N : ℝ := (2 : ℝ) ^ n with hNdef
  have hNpos : 0 < N := by positivity
  set L : ℝ := (ℓ : ℝ) with hLdef
  set u : ℝ := N / L ^ 2 with hu
  have hL2 : 0 < L ^ 2 := by positivity
  have huL : L ^ 4 ≤ u := by
    rw [hu, le_div_iff₀ hL2]
    nlinarith
  have hu_big : (1600000000 : ℝ) ≤ u := by
    have : (500 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hℓ500 4
    nlinarith
  have hexp : 2 * u ≤ Real.exp (u / 20000) := by
    have h := Real.quadratic_le_exp_of_nonneg (x := u / 20000) (by positivity)
    nlinarith
  have hkey : 2 * L ^ 2 * Real.exp (-((1 / 100 : ℝ) ^ 2 * N / (2 * L ^ 2))) ≤ L ^ 6 / N := by
    have he : -((1 / 100 : ℝ) ^ 2 * N / (2 * L ^ 2)) = -(u / 20000) := by
      rw [hu]
      field_simp
      ring
    rw [he, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hNpos]
    have hNu : N = u * L ^ 2 := by
      rw [hu]
      field_simp
    rw [hNu]
    have hL1 : 1 ≤ L ^ 2 := by nlinarith
    have : 2 * L ^ 2 * (u * L ^ 2) ≤ L ^ 6 * Real.exp (u / 20000) := by
      have h1' : 2 * u * L ^ 4 ≤ Real.exp (u / 20000) * L ^ 4 :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
      have h2' : Real.exp (u / 20000) * L ^ 4 ≤ Real.exp (u / 20000) * L ^ 6 := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        calc L ^ 4 = L ^ 4 * 1 := by ring
          _ ≤ L ^ 4 * L ^ 2 := mul_le_mul_of_nonneg_left hL1 (by positivity)
          _ = L ^ 6 := by ring
      nlinarith
    linarith
  calc L ^ 6 / N + 2 * L ^ 2 * Real.exp (-((1 / 100 : ℝ) ^ 2 * N / (2 * L ^ 2)))
      ≤ L ^ 6 / N + L ^ 6 / N := by linarith
    _ = 2 * L ^ 6 / N := by ring
