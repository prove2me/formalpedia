-- Prove2me | solution 1 for DCPFourierNoGo.claim_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:33:05.283163+00:00
-- url     : https://prove2.me/submissions/fa268bfe-4d60-4eba-ac72-abcb663b450c

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_8e.hex_b8.Def_DCPFourierNoGo_RegevState
import Theorems.hex_60.hex_2e.Thm_TraceNormSeminorm_traceNorm_sum_le
import Theorems.hex_1a.hex_0c.Thm_TraceNormSeminorm_traceNorm_smul
import Theorems.hex_09.hex_61.Thm_TraceNormSeminorm_traceNorm_add_le

open DCPFourierNoGo
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C41

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma phase_mul_self (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : phase n d h * phase n d h = 1 := by
  unfold phase
  rw [← pow_add, ← two_mul, pow_mul]
  simp

lemma star_phase (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : star (phase n d h) = phase n d h := by
  unfold phase
  simp [star_pow]

lemma norm_phase (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : ‖phase n d h‖ = 1 := by
  unfold phase
  simp

/-- Entry formula for the dephasing channel. -/
lemma dephaseBy_apply {E κ : Type} [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ]
    (key : E → κ) (ρ : Matrix E E ℂ) (p q : E) :
    dephaseBy key ρ p q = if key p = key q then ρ p q else 0 := by
  unfold dephaseBy keyProj
  rw [Matrix.sum_apply]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : key p = key q
  · rw [if_pos h, Finset.sum_eq_single (key p)]
    · simp [h]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hx : key p = x
    · have : ¬ key q = x := fun h' => h (hx.trans h'.symm)
      simp [this]
    · simp [hx]

/-- The closed-form vector `ψ_{y,z}`. -/
noncomputable def psi {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) : InSpace ι K n → ℂ :=
  fun p => if p.1 = (digestVec H y, z) ∧ p.2.2 = f0 n y p.2.1 ∧ f1 n y p.2.1 = z then
    phase n d (f0 n y p.2.1) else 0

lemma block_eq {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    (∑ b : ι → Bool, ∑ b' : ι → Bool,
      if f1 n y b = z ∧ f1 n y b' = z then
        (phase n d (f0 n y b) * phase n d (f0 n y b')) •
          Matrix.single (((digestVec H y, z), (b, f0 n y b)) : InSpace ι K n)
            ((digestVec H y, z), (b', f0 n y b')) (1 : ℂ)
      else 0) = vecMulVec (psi H d y z) (star (psi H d y z)) := by
  ext p q
  rw [Matrix.sum_apply, Finset.sum_eq_single p.2.1]
  · rw [Matrix.sum_apply, Finset.sum_eq_single q.2.1]
    · rw [vecMulVec_apply]
      unfold psi
      simp only [Pi.star_apply]
      by_cases hp : p.1 = (digestVec H y, z) ∧ p.2.2 = f0 n y p.2.1 ∧ f1 n y p.2.1 = z
      · by_cases hq : q.1 = (digestVec H y, z) ∧ q.2.2 = f0 n y q.2.1 ∧ f1 n y q.2.1 = z
        · rw [if_pos hp, if_pos hq, if_pos ⟨hp.2.2, hq.2.2⟩, star_phase]
          have e1 : (((digestVec H y, z), (p.2.1, f0 n y p.2.1)) : InSpace ι K n) = p := by
            ext <;> simp [hp.1, hp.2.1]
          have e2 : (((digestVec H y, z), (q.2.1, f0 n y q.2.1)) : InSpace ι K n) = q := by
            ext <;> simp [hq.1, hq.2.1]
          rw [Matrix.smul_apply, e1, e2, Matrix.single_apply_same, smul_eq_mul, mul_one]
        · rw [if_neg hq]
          simp only [star_zero, mul_zero]
          split_ifs with h1
          · rw [Matrix.smul_apply, Matrix.single_apply]
            rw [if_neg]
            · simp
            · rintro ⟨-, h2⟩
              apply hq
              refine ⟨?_, ?_, h1.2⟩
              · rw [← h2]
              · rw [← h2]
          · rfl
      · rw [if_neg hp, zero_mul]
        split_ifs with h1
        · rw [Matrix.smul_apply, Matrix.single_apply]
          rw [if_neg]
          · simp
          · rintro ⟨h2, -⟩
            apply hp
            refine ⟨?_, ?_, h1.1⟩
            · rw [← h2]
            · rw [← h2]
        · rfl
    · intro b' _ hb'
      split_ifs with h1
      · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
        · simp
        · rintro ⟨-, h2⟩
          apply hb'
          rw [← h2]
      · rfl
    · simp
  · intro b _ hb
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero (fun b' _ => ?_)
    split_ifs with h1
    · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
      · simp
      · rintro ⟨h2, -⟩
        apply hb
        rw [← h2]
    · rfl
  · simp


lemma rho_eq {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n)) :
    rho H d = ((2 : ℂ) ^ Fintype.card ι * ((2 : ℂ) ^ n) ^ Fintype.card ι)⁻¹ •
      ∑ y : ι → ZMod (2 ^ n), ∑ z : ZMod (2 ^ (n - 1)),
        vecMulVec (psi H d y z) (star (psi H d y z)) := by
  unfold rho
  congr 1
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
  exact block_eq H d y z

/-- The part of `ψ_{y,z}` with `b_i = 0`. -/
noncomputable def alpha (i : ι) {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) : InSpace ι K n → ℂ :=
  fun p => if p.2.1 i = false then psi H d y z p else 0

/-- The part of `ψ_{y,z}` with `b_i = 1`. -/
noncomputable def beta (i : ι) {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) : InSpace ι K n → ℂ :=
  fun p => if p.2.1 i = true then psi H d y z p else 0

lemma D_eq (i : ι) {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n)) :
    rho H d - rhoDephOne H d i =
      ((2 : ℂ) ^ Fintype.card ι * ((2 : ℂ) ^ n) ^ Fintype.card ι)⁻¹ •
        ∑ y : ι → ZMod (2 ^ n), ∑ z : ZMod (2 ^ (n - 1)),
          (vecMulVec (alpha i H d y z) (star (beta i H d y z)) +
            vecMulVec (beta i H d y z) (star (alpha i H d y z))) := by
  ext p q
  rw [Matrix.sub_apply, rhoDephOne, dephaseBy_apply, rho_eq]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, vecMulVec_apply,
    smul_eq_mul, Pi.star_apply]
  unfold alpha beta
  cases hp : p.2.1 i <;> cases hq : q.2.1 i <;> simp

lemma sum_update_avg {M : Type} [AddCommMonoid M] {n : ℕ} (i : ι)
    (F : (ι → ZMod (2 ^ n)) → M) :
    ∑ y : ι → ZMod (2 ^ n), ∑ t : ZMod (2 ^ n), F (Function.update y i t) =
      Fintype.card (ZMod (2 ^ n)) • ∑ y, F y := by
  have h1 : ∀ y : ι → ZMod (2 ^ n), ∑ t : ZMod (2 ^ n), F (Function.update y i t) =
      ∑ s : ZMod (2 ^ n), F (y + (Pi.single i s : ι → ZMod (2 ^ n))) := by
    intro y
    refine Fintype.sum_equiv (Equiv.subRight (y i)) _ _ (fun t => ?_)
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ s : ZMod (2 ^ n), ∑ y : ι → ZMod (2 ^ n), F (y + (Pi.single i s : ι → ZMod (2 ^ n))) =
      ∑ y, F y := by
    intro s
    exact Fintype.sum_equiv (Equiv.addRight (Pi.single i s : ι → ZMod (2 ^ n))) _ _ (fun y => rfl)
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ]

lemma fy_update_of_false {n : ℕ} (y : ι → ZMod (2 ^ n)) (i : ι) (t : ZMod (2 ^ n))
    (b : ι → Bool) (hb : b i = false) :
    fy n (Function.update y i t) b = fy n y b := by
  unfold fy
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j = i
  · subst hj; simp [hb]
  · simp [Function.update_apply, hj]

lemma digestVec_update {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (y : ι → ZMod (2 ^ n))
    (i : ι) (t : ZMod (2 ^ n)) :
    digestVec H (Function.update y i t) = Function.update (digestVec H y) i (H i t) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [digestVec]
  · simp [digestVec, Function.update_apply, hj]

/-- `α_{y,z}` after inserting `t` at coordinate `i` depends on `t` only through `H_i(t)`. -/
noncomputable def Avec (i : ι) {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) (a : Fin K) : InSpace ι K n → ℂ :=
  fun p => if p.1 = (Function.update (digestVec H y) i a, z) ∧ p.2.2 = f0 n y p.2.1 ∧
      p.2.1 i = false ∧ f1 n y p.2.1 = z then phase n d (f0 n y p.2.1) else 0

/-- `φ₁(y_{-i}, z, a)`: the sum of the `b_i = 1` parts over the labels `t` with `H_i(t) = a`. -/
noncomputable def Phi (i : ι) {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) (a : Fin K) : InSpace ι K n → ℂ :=
  ∑ t ∈ Finset.univ.filter (fun t => H i t = a), beta i H d (Function.update y i t) z

lemma alpha_update (i : ι) {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) (t : ZMod (2 ^ n)) :
    alpha i H d (Function.update y i t) z = Avec i H d y z (H i t) := by
  funext p
  unfold alpha Avec psi
  by_cases hb : p.2.1 i = false
  · have h0 : f0 n (Function.update y i t) p.2.1 = f0 n y p.2.1 := by
      unfold f0; rw [fy_update_of_false _ _ _ _ hb]
    have h1 : f1 n (Function.update y i t) p.2.1 = f1 n y p.2.1 := by
      unfold f1; rw [fy_update_of_false _ _ _ _ hb]
    rw [h0, h1, digestVec_update]
    simp [hb]
  · simp [hb]

lemma vecMulVec_sum_right {E σ : Type} (u : E → ℂ) (s : Finset σ) (v : σ → E → ℂ) :
    vecMulVec u (star (∑ t ∈ s, v t)) = ∑ t ∈ s, vecMulVec u (star (v t)) := by
  ext p q
  simp [vecMulVec_apply, Matrix.sum_apply, Finset.mul_sum, Finset.sum_apply]

lemma vecMulVec_sum_left {E σ : Type} (u : E → ℂ) (s : Finset σ) (v : σ → E → ℂ) :
    vecMulVec (∑ t ∈ s, v t) (star u) = ∑ t ∈ s, vecMulVec (v t) (star u) := by
  ext p q
  simp [vecMulVec_apply, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]

lemma group_eq (i : ι) {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    ∑ t : ZMod (2 ^ n),
      (vecMulVec (alpha i H d (Function.update y i t) z)
          (star (beta i H d (Function.update y i t) z)) +
        vecMulVec (beta i H d (Function.update y i t) z)
          (star (alpha i H d (Function.update y i t) z))) =
    ∑ a : Fin K, (vecMulVec (Avec i H d y z a) (star (Phi i H d y z a)) +
        vecMulVec (Phi i H d y z a) (star (Avec i H d y z a))) := by
  simp_rw [alpha_update]
  rw [← Finset.sum_fiberwise Finset.univ (fun t => H i t)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold Phi
  rw [vecMulVec_sum_right, vecMulVec_sum_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [(Finset.mem_filter.mp ht).2]


/-- Squared Euclidean norm of a vector. -/
noncomputable def nsq {E : Type} [Fintype E] (u : E → ℂ) : ℝ := ∑ p, ‖u p‖ ^ 2

lemma nsq_nonneg {E : Type} [Fintype E] (u : E → ℂ) : 0 ≤ nsq u :=
  Finset.sum_nonneg (fun p _ => by positivity)

/-- Norm of a vector supported on the basis states `((X), (b, g b))`, `P b`, with unimodular
coefficients. -/
lemma nsq_form {n K : ℕ} (X : (ι → Fin K) × ZMod (2 ^ (n - 1))) (g : (ι → Bool) → Bool)
    (P : (ι → Bool) → Prop) [DecidablePred P] (w : (ι → Bool) → ℂ) (hw : ∀ b, ‖w b‖ = 1) :
    nsq (fun p : InSpace ι K n => if p.1 = X ∧ p.2.2 = g p.2.1 ∧ P p.2.1 then w p.2.1 else 0) =
      ((Finset.univ.filter P).card : ℝ) := by
  unfold nsq
  rw [Fintype.sum_prod_type, Finset.sum_eq_single X]
  · rw [Fintype.sum_prod_type]
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single (g b)]
    · by_cases hP : P b
      · simp [hP, hw]
      · simp [hP]
    · intro h _ hh
      simp [hh]
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero (fun q _ => ?_)
    simp [hx]
  · simp

lemma nsq_sum_disjoint {E σ : Type} [Fintype E] (T : Finset σ) (w : σ → E → ℂ)
    (h : ∀ p, ∀ t ∈ T, ∀ t' ∈ T, w t p ≠ 0 → w t' p ≠ 0 → t = t') :
    nsq (∑ t ∈ T, w t) = ∑ t ∈ T, nsq (w t) := by
  unfold nsq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_apply]
  by_cases hex : ∃ t ∈ T, w t p ≠ 0
  · obtain ⟨t0, ht0, hne⟩ := hex
    have hz : ∀ t ∈ T, t ≠ t0 → w t p = 0 := by
      intro t ht htt
      by_contra hc
      exact htt (h p t ht t0 ht0 hc hne)
    rw [Finset.sum_eq_single_of_mem t0 ht0 hz, Finset.sum_eq_single_of_mem t0 ht0]
    intro t ht htt
    rw [hz t ht htt]; simp
  · push_neg at hex
    rw [Finset.sum_eq_zero hex]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    symm
    refine Finset.sum_eq_zero (fun t ht => ?_)
    rw [hex t ht]; simp

/-- A value of `Z_N` is determined by its top bit and its low `n-1` bits. -/
lemma eq_of_f0_f1 {n : ℕ} (hn : 1 ≤ n) (v w : ZMod (2 ^ n))
    (h0 : decide (2 ^ (n - 1) ≤ v.val) = decide (2 ^ (n - 1) ≤ w.val))
    (h1 : (v.val : ZMod (2 ^ (n - 1))) = (w.val : ZMod (2 ^ (n - 1)))) : v = w := by
  have hv := ZMod.val_lt v
  have hw := ZMod.val_lt w
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  set M := 2 ^ (n - 1) with hM
  have hMpos : 0 < M := by positivity
  apply ZMod.val_injective
  have hq : v.val / M = w.val / M := by
    by_cases hvM : M ≤ v.val
    · have hwM : M ≤ w.val := by simpa [hvM] using h0
      rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega),
        Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    · have hwM : ¬ M ≤ w.val := by simpa [hvM] using h0
      rw [Nat.div_eq_of_lt_le (k := 0) (by omega) (by omega),
        Nat.div_eq_of_lt_le (k := 0) (by omega) (by omega)]
  rw [← Nat.div_add_mod v.val M, ← Nat.div_add_mod w.val M, hq, h1]

lemma fy_update_sub {n : ℕ} (y : ι → ZMod (2 ^ n)) (i : ι) (t t' : ZMod (2 ^ n))
    (b : ι → Bool) (hb : b i = true) :
    fy n (Function.update y i t) b - fy n (Function.update y i t') b = t - t' := by
  unfold fy
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [hb]
  · intro j _ hj
    simp [hj]
  · simp

lemma t_unique {n : ℕ} (hn : 1 ≤ n) (y : ι → ZMod (2 ^ n)) (i : ι) (t t' : ZMod (2 ^ n))
    (b : ι → Bool) (hb : b i = true)
    (h0 : f0 n (Function.update y i t) b = f0 n (Function.update y i t') b)
    (h1 : f1 n (Function.update y i t) b = f1 n (Function.update y i t') b) : t = t' := by
  have := eq_of_f0_f1 hn _ _ h0 h1
  have h2 := fy_update_sub y i t t' b hb
  rw [this, sub_self] at h2
  exact (sub_eq_zero.mp h2.symm)

lemma card_filter_coord (i : ι) (c : Bool) :
    ((Finset.univ.filter (fun b : ι → Bool => b i = c)).card : ℝ) =
      (2 : ℝ) ^ Fintype.card ι / 2 := by
  have hsym : (Finset.univ.filter (fun b : ι → Bool => b i = true)).card =
      (Finset.univ.filter (fun b : ι → Bool => b i = false)).card := by
    refine Finset.card_bij' (fun b _ => Function.update b i false)
      (fun b _ => Function.update b i true) ?_ ?_ ?_ ?_
    · intro b _; simp
    · intro b _; simp
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      funext j; by_cases hj : j = i
      · subst hj; simp [hb]
      · simp [hj]
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      funext j; by_cases hj : j = i
      · subst hj; simp [hb]
      · simp [hj]
  have htot : (Finset.univ.filter (fun b : ι → Bool => b i = true)).card +
      (Finset.univ.filter (fun b : ι → Bool => b i = false)).card = 2 ^ Fintype.card ι := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ι → Bool)))
      (fun b : ι → Bool => b i = true)
    simp only [Bool.not_eq_true] at this
    rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  cases c
  · rw [← hsym] at htot ⊢
    have : ((Finset.univ.filter (fun b : ι → Bool => b i = true)).card : ℝ) * 2 =
        (2 : ℝ) ^ Fintype.card ι := by exact_mod_cast (by omega : _ * 2 = 2 ^ Fintype.card ι)
    linarith
  · have : ((Finset.univ.filter (fun b : ι → Bool => b i = true)).card : ℝ) * 2 =
        (2 : ℝ) ^ Fintype.card ι := by exact_mod_cast (by omega : _ * 2 = 2 ^ Fintype.card ι)
    linarith


lemma nsq_Avec (i : ι) {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) (a : Fin K) :
    nsq (Avec i H d y z a) =
      ((Finset.univ.filter (fun b : ι → Bool => b i = false ∧ f1 n y b = z)).card : ℝ) := by
  have := nsq_form (n := n) (K := K) (Function.update (digestVec H y) i a, z) (f0 n y)
    (fun b : ι → Bool => b i = false ∧ f1 n y b = z) (fun b => phase n d (f0 n y b))
    (fun b => norm_phase _ _ _)
  exact this

lemma nsq_beta (i : ι) {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    nsq (beta i H d y z) =
      ((Finset.univ.filter (fun b : ι → Bool => b i = true ∧ f1 n y b = z)).card : ℝ) := by
  have hb : beta i H d y z = fun p : InSpace ι K n =>
      if p.1 = (digestVec H y, z) ∧ p.2.2 = f0 n y p.2.1 ∧ (p.2.1 i = true ∧ f1 n y p.2.1 = z)
      then phase n d (f0 n y p.2.1) else 0 := by
    funext p
    unfold beta psi
    by_cases h1 : p.2.1 i = true <;> simp [h1]
  rw [hb]
  have := nsq_form (n := n) (K := K) (digestVec H y, z) (f0 n y)
    (fun b : ι → Bool => b i = true ∧ f1 n y b = z) (fun b => phase n d (f0 n y b))
    (fun b => norm_phase _ _ _)
  exact this

lemma nsq_Phi (i : ι) {n K : ℕ} (hn : 1 ≤ n) (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) (a : Fin K) :
    nsq (Phi i H d y z a) = ∑ t ∈ Finset.univ.filter (fun t => H i t = a),
      nsq (beta i H d (Function.update y i t) z) := by
  unfold Phi
  apply nsq_sum_disjoint
  intro p t _ t' _ h1 h2
  unfold beta psi at h1 h2
  by_cases hb : p.2.1 i = true
  · simp only [hb, if_true] at h1 h2
    by_cases c1 : p.1 = (digestVec H (Function.update y i t), z) ∧
        p.2.2 = f0 n (Function.update y i t) p.2.1 ∧ f1 n (Function.update y i t) p.2.1 = z
    · by_cases c2 : p.1 = (digestVec H (Function.update y i t'), z) ∧
          p.2.2 = f0 n (Function.update y i t') p.2.1 ∧ f1 n (Function.update y i t') p.2.1 = z
      · exact t_unique hn y i t t' p.2.1 hb (c1.2.1.symm.trans c2.2.1) (c1.2.2.trans c2.2.2.symm)
      · rw [if_neg c2] at h2; exact absurd rfl h2
    · rw [if_neg c1] at h1; exact absurd rfl h1
  · simp only [hb] at h1
    exact absurd rfl h1

lemma sum_card_fiber (i : ι) {n : ℕ} (y : ι → ZMod (2 ^ n)) (c : Bool) :
    ∑ z : ZMod (2 ^ (n - 1)),
      ((Finset.univ.filter (fun b : ι → Bool => b i = c ∧ f1 n y b = z)).card : ℝ) =
      (2 : ℝ) ^ Fintype.card ι / 2 := by
  rw [← card_filter_coord i c]
  have := Finset.card_eq_sum_card_fiberwise (f := f1 n y)
    (s := Finset.univ.filter (fun b : ι → Bool => b i = c)) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [this]
  push_cast
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.filter_filter]

lemma sum_nsq_Avec (i : ι) {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (a : Fin K) :
    ∑ z : ZMod (2 ^ (n - 1)), nsq (Avec i H d y z a) = (2 : ℝ) ^ Fintype.card ι / 2 := by
  simp_rw [nsq_Avec]
  exact sum_card_fiber i y false

lemma sum_nsq_Phi (i : ι) {n K : ℕ} (hn : 1 ≤ n) (H : ι → ZMod (2 ^ n) → Fin K)
    (d : ZMod (2 ^ n)) (y : ι → ZMod (2 ^ n)) (a : Fin K) :
    ∑ z : ZMod (2 ^ (n - 1)), nsq (Phi i H d y z a) =
      ((Finset.univ.filter (fun t => H i t = a)).card : ℝ) * ((2 : ℝ) ^ Fintype.card ι / 2) := by
  simp_rw [nsq_Phi i hn, nsq_beta]
  rw [Finset.sum_comm]
  simp_rw [sum_card_fiber i _ true]
  rw [Finset.sum_const, nsmul_eq_mul]


/-! ### Trace-norm facts -/

noncomputable def vnorm {E : Type} [Fintype E] (u : E → ℂ) : ℝ := Real.sqrt (∑ p, ‖u p‖ ^ 2)

lemma star_dot_self' {E : Type} [Fintype E] (u : E → ℂ) :
    star u ⬝ᵥ u = ((∑ p, ‖u p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma vecMulVec_mul_vecMulVec' {E : Type} [Fintype E] (a b c d : E → ℂ) :
    vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext p q
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma traceNorm_vecMulVec {E : Type} [Fintype E] [DecidableEq E] (u v : E → ℂ) :
    WildeQIT.traceNorm (vecMulVec u (star v)) = vnorm u * vnorm v := by
  unfold WildeQIT.traceNorm vnorm
  set s2 := ∑ p, ‖u p‖ ^ 2 with hs2
  set t2 := ∑ p, ‖v p‖ ^ 2 with ht2
  have hs0 : 0 ≤ s2 := Finset.sum_nonneg (fun p _ => by positivity)
  have ht0 : 0 ≤ t2 := Finset.sum_nonneg (fun p _ => by positivity)
  have hMM : (vecMulVec u (star v))ᴴ * vecMulVec u (star v) = (s2 : ℂ) • vecMulVec v (star v) := by
    rw [conjTranspose_vecMulVec, star_star, vecMulVec_mul_vecMulVec', star_dot_self']
  rw [hMM]
  by_cases ht : t2 = 0
  · have hv : v = 0 := by
      funext p
      have h1 : ‖v p‖ ^ 2 = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => by positivity)).mp ht.symm.symm p (Finset.mem_univ p)
        exact this
      simpa using h1
    simp [hv, ht]
  · have htpos : 0 < t2 := lt_of_le_of_ne ht0 (Ne.symm ht)
    set B : Matrix E E ℂ := (((Real.sqrt s2 / Real.sqrt t2 : ℝ)) : ℂ) • vecMulVec v (star v) with hB
    have hBpsd : (0 : Matrix E E ℂ) ≤ B := by
      rw [Matrix.nonneg_iff_posSemidef]
      apply Matrix.PosSemidef.smul (posSemidef_vecMulVec_self_star v)
      exact_mod_cast (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hBB : B * B = (s2 : ℂ) • vecMulVec v (star v) := by
      rw [hB, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec', star_dot_self', smul_smul, smul_smul]
      congr 1
      have hst : Real.sqrt t2 ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
      have : (Real.sqrt s2 / Real.sqrt t2) * (t2 * (Real.sqrt s2 / Real.sqrt t2)) = s2 := by
        field_simp
        rw [Real.sq_sqrt hs0, Real.sq_sqrt ht0]
        ring
      rw [← ht2]
      have h2 : (Real.sqrt s2 / Real.sqrt t2) * (Real.sqrt s2 / Real.sqrt t2) * t2 = s2 := by
        calc _ = Real.sqrt s2 / Real.sqrt t2 * (t2 * (Real.sqrt s2 / Real.sqrt t2)) := by ring
          _ = s2 := this
      exact_mod_cast h2
    rw [CFC.sqrt_unique hBB hBpsd, hB, Matrix.trace_smul, trace_vecMulVec, ← dotProduct_comm, star_dot_self']
    -- goal: (↑(√s2/√t2) • ↑t2).re = √s2 * √t2
    simp only [smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hst : Real.sqrt t2 ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
    field_simp
    rw [Real.sq_sqrt ht0]


lemma wilde_eq_qalg {E : Type} [Fintype E] [DecidableEq E] (M : Matrix E E ℂ) :
    WildeQIT.traceNorm M = QAlgorithms.traceNorm M := by
  unfold WildeQIT.traceNorm QAlgorithms.traceNorm
  have h0 : (0 : Matrix E E ℂ) ≤ Mᴴ * M := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  rw [CFC.sqrt_eq_real_sqrt _ h0, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]

lemma tn_sum_le {E σ : Type} [Fintype E] [DecidableEq E] (s : Finset σ) (f : σ → Matrix E E ℂ) :
    WildeQIT.traceNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, WildeQIT.traceNorm (f k) := by
  simp_rw [wilde_eq_qalg]
  exact TraceNormSeminorm.traceNorm_sum_le s f

lemma tn_add_le {E : Type} [Fintype E] [DecidableEq E] (A B : Matrix E E ℂ) :
    WildeQIT.traceNorm (A + B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B := by
  simp_rw [wilde_eq_qalg]
  exact TraceNormSeminorm.traceNorm_add_le A B

lemma tn_smul {E : Type} [Fintype E] [DecidableEq E] (c : ℂ) (A : Matrix E E ℂ) :
    WildeQIT.traceNorm (c • A) = ‖c‖ * WildeQIT.traceNorm A := by
  simp_rw [wilde_eq_qalg]
  exact TraceNormSeminorm.traceNorm_smul c A

/-! ### The per-sample bound -/

lemma block_bound (i : ι) {n K : ℕ} (hn : 1 ≤ n) (H : ι → ZMod (2 ^ n) → Fin K)
    (d : ZMod (2 ^ n)) (y : ι → ZMod (2 ^ n)) :
    ∑ z : ZMod (2 ^ (n - 1)), ∑ a : Fin K,
        (WildeQIT.traceNorm (vecMulVec (Avec i H d y z a) (star (Phi i H d y z a))) +
          WildeQIT.traceNorm (vecMulVec (Phi i H d y z a) (star (Avec i H d y z a)))) ≤
      (2 : ℝ) ^ Fintype.card ι * (Real.sqrt K * Real.sqrt (2 ^ n)) := by
  simp_rw [traceNorm_vecMulVec]
  rw [Finset.sum_comm]
  set x : ℝ := (2 : ℝ) ^ Fintype.card ι / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hstep : ∀ a : Fin K, ∑ z : ZMod (2 ^ (n - 1)),
      (vnorm (Avec i H d y z a) * vnorm (Phi i H d y z a) +
        vnorm (Phi i H d y z a) * vnorm (Avec i H d y z a)) ≤
      (2 : ℝ) ^ Fintype.card ι *
        Real.sqrt ((Finset.univ.filter (fun t => H i t = a)).card : ℝ) := by
    intro a
    have h1 : ∑ z : ZMod (2 ^ (n - 1)),
        (vnorm (Avec i H d y z a) * vnorm (Phi i H d y z a) +
          vnorm (Phi i H d y z a) * vnorm (Avec i H d y z a)) =
        2 * ∑ z : ZMod (2 ^ (n - 1)),
          Real.sqrt (nsq (Avec i H d y z a)) * Real.sqrt (nsq (Phi i H d y z a)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      unfold vnorm nsq
      ring
    rw [h1]
    have h2 := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (ZMod (2 ^ (n - 1))))
      (f := fun z => nsq (Avec i H d y z a)) (g := fun z => nsq (Phi i H d y z a))
      (fun z => nsq_nonneg _) (fun z => nsq_nonneg _)
    rw [sum_nsq_Avec, sum_nsq_Phi i hn] at h2
    have h3 : Real.sqrt x * Real.sqrt (((Finset.univ.filter (fun t => H i t = a)).card : ℝ) * x) =
        x * Real.sqrt ((Finset.univ.filter (fun t => H i t = a)).card : ℝ) := by
      rw [Real.sqrt_mul (by positivity), mul_comm (Real.sqrt _) (Real.sqrt x), ← mul_assoc,
        Real.mul_self_sqrt hx0]
    rw [← hx, h3] at h2
    have h4 : (2 : ℝ) ^ Fintype.card ι = 2 * x := by rw [hx]; ring
    rw [h4]
    nlinarith [h2]
  calc ∑ a : Fin K, ∑ z : ZMod (2 ^ (n - 1)),
        (vnorm (Avec i H d y z a) * vnorm (Phi i H d y z a) +
          vnorm (Phi i H d y z a) * vnorm (Avec i H d y z a))
      ≤ ∑ a : Fin K, (2 : ℝ) ^ Fintype.card ι *
          Real.sqrt ((Finset.univ.filter (fun t => H i t = a)).card : ℝ) :=
        Finset.sum_le_sum (fun a _ => hstep a)
    _ = (2 : ℝ) ^ Fintype.card ι * ∑ a : Fin K,
          Real.sqrt 1 * Real.sqrt ((Finset.univ.filter (fun t => H i t = a)).card : ℝ) := by
        rw [Finset.mul_sum]; simp
    _ ≤ (2 : ℝ) ^ Fintype.card ι * (Real.sqrt (∑ a : Fin K, (1 : ℝ)) *
          Real.sqrt (∑ a : Fin K, ((Finset.univ.filter (fun t => H i t = a)).card : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.sum_sqrt_mul_sqrt_le _ (fun _ => zero_le_one) (fun _ => by positivity)
    _ = (2 : ℝ) ^ Fintype.card ι * (Real.sqrt K * Real.sqrt (2 ^ n)) := by
        congr 2
        · simp
        · congr 1
          have := Finset.card_eq_sum_card_fiberwise (f := H i)
            (s := (Finset.univ : Finset (ZMod (2 ^ n)))) (t := Finset.univ)
            (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
          rw [Finset.card_univ, ZMod.card] at this
          exact_mod_cast this.symm

end C41

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (n K : ℕ) (hn : 1 ≤ n)
    (H : ι → ZMod (2 ^ n) → Fin K) (i : ι) (d : ZMod (2 ^ n)) :
    WildeQIT.traceNorm (rho H d - rhoDephOne H d i) ≤ Real.sqrt ((K : ℝ) / 2 ^ n) := by
  classical
  set m := Fintype.card ι with hm
  set Y : (ι → ZMod (2 ^ n)) → ZMod (2 ^ (n - 1)) → Fin K →
      Matrix (InSpace ι K n) (InSpace ι K n) ℂ := fun y z a =>
    vecMulVec (C41.Avec i H d y z a) (star (C41.Phi i H d y z a)) +
      vecMulVec (C41.Phi i H d y z a) (star (C41.Avec i H d y z a)) with hY
  set X : (ι → ZMod (2 ^ n)) → ZMod (2 ^ (n - 1)) →
      Matrix (InSpace ι K n) (InSpace ι K n) ℂ := fun y z =>
    vecMulVec (C41.alpha i H d y z) (star (C41.beta i H d y z)) +
      vecMulVec (C41.beta i H d y z) (star (C41.alpha i H d y z)) with hX
  have hXY : ∑ y, ∑ z, ∑ a, Y y z a = (2 ^ n : ℕ) • ∑ y, ∑ z, X y z := by
    have := C41.sum_update_avg (M := Matrix (InSpace ι K n) (InSpace ι K n) ℂ) i
      (fun y : ι → ZMod (2 ^ n) => ∑ z : ZMod (2 ^ (n - 1)), X y z)
    rw [ZMod.card] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    calc ∑ z, ∑ a, Y y z a
        = ∑ z : ZMod (2 ^ (n - 1)), ∑ t : ZMod (2 ^ n), X (Function.update y i t) z :=
          Finset.sum_congr rfl (fun z _ => (C41.group_eq i H d y z).symm)
      _ = ∑ t : ZMod (2 ^ n), ∑ z : ZMod (2 ^ (n - 1)), X (Function.update y i t) z :=
          Finset.sum_comm
  have hD : rho H d - rhoDephOne H d i =
      (((1 : ℝ) / (2 ^ m * (2 ^ n) ^ m * 2 ^ n) : ℝ) : ℂ) • ∑ y, ∑ z, ∑ a, Y y z a := by
    rw [C41.D_eq, hXY, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    push_cast
    field_simp
    rfl
  have hc0 : (0 : ℝ) ≤ 1 / (2 ^ m * (2 ^ n) ^ m * 2 ^ n) := by positivity
  rw [hD, C41.tn_smul, Complex.norm_real, Real.norm_of_nonneg hc0]
  have hbound : WildeQIT.traceNorm (∑ y, ∑ z, ∑ a, Y y z a) ≤
      ((2 : ℝ) ^ n) ^ m * ((2 : ℝ) ^ m * (Real.sqrt K * Real.sqrt (2 ^ n))) := by
    calc WildeQIT.traceNorm (∑ y, ∑ z, ∑ a, Y y z a)
        ≤ ∑ y, WildeQIT.traceNorm (∑ z, ∑ a, Y y z a) := C41.tn_sum_le _ _
      _ ≤ ∑ y, ∑ z, WildeQIT.traceNorm (∑ a, Y y z a) :=
          Finset.sum_le_sum (fun y _ => C41.tn_sum_le _ _)
      _ ≤ ∑ y, ∑ z, ∑ a, WildeQIT.traceNorm (Y y z a) :=
          Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun z _ => C41.tn_sum_le _ _))
      _ ≤ ∑ y, ∑ z, ∑ a,
            (WildeQIT.traceNorm (vecMulVec (C41.Avec i H d y z a) (star (C41.Phi i H d y z a))) +
              WildeQIT.traceNorm (vecMulVec (C41.Phi i H d y z a) (star (C41.Avec i H d y z a)))) :=
          Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun z _ =>
            Finset.sum_le_sum (fun a _ => C41.tn_add_le _ _)))
      _ ≤ ∑ _y : ι → ZMod (2 ^ n), (2 : ℝ) ^ m * (Real.sqrt K * Real.sqrt (2 ^ n)) :=
          Finset.sum_le_sum (fun y _ => C41.block_bound i hn H d y)
      _ = ((2 : ℝ) ^ n) ^ m * ((2 : ℝ) ^ m * (Real.sqrt K * Real.sqrt (2 ^ n))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
          push_cast
          ring
  calc 1 / (2 ^ m * (2 ^ n) ^ m * 2 ^ n) * WildeQIT.traceNorm (∑ y, ∑ z, ∑ a, Y y z a)
      ≤ 1 / (2 ^ m * (2 ^ n) ^ m * 2 ^ n) *
          (((2 : ℝ) ^ n) ^ m * ((2 : ℝ) ^ m * (Real.sqrt K * Real.sqrt (2 ^ n)))) :=
        mul_le_mul_of_nonneg_left hbound hc0
    _ = Real.sqrt K * Real.sqrt (2 ^ n) / 2 ^ n := by
        field_simp
    _ = Real.sqrt ((K : ℝ) / 2 ^ n) := by
        rw [Real.sqrt_div' _ (by positivity)]
        have h2n : (0 : ℝ) < Real.sqrt (2 ^ n) := Real.sqrt_pos.mpr (by positivity)
        have hN : (2 : ℝ) ^ n = Real.sqrt (2 ^ n) * Real.sqrt (2 ^ n) :=
          (Real.mul_self_sqrt (by positivity)).symm
        calc Real.sqrt K * Real.sqrt (2 ^ n) / 2 ^ n
            = Real.sqrt K * Real.sqrt (2 ^ n) / (Real.sqrt (2 ^ n) * Real.sqrt (2 ^ n)) := by
              rw [← hN]
          _ = Real.sqrt K / Real.sqrt (2 ^ n) := by
              field_simp
