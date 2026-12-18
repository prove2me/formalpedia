-- Prove2me | solution 1 for ClassicalSimQ.proposition_C_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:50:12.350293+00:00
-- url     : https://prove2.me/submissions/467e983d-7886-4424-bc3f-b37802aad5c0

import Mathlib
import Definitions.hex_d8.hex_85.Def_ClassicalSimQ_Sim
import Definitions.hex_11.hex_b7.Def_ClassicalSimQ_BellSim
import Definitions.hex_12.hex_23.Def_ObliviousRSP_maxEnt

open ClassicalSimQ MeasureTheory Matrix
open scoped Kronecker ComplexOrder ComplexConjugate

namespace PropC2

/-- `ω = e^{2πi/d}`. -/
noncomputable def om (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

lemma om_prim (n : ℕ) : IsPrimitiveRoot (om (n + 1)) (n + 1) := by
  have := Complex.isPrimitiveRoot_exp (n + 1) (by omega)
  simpa [om] using this

lemma om_norm (n : ℕ) : ‖om (n + 1)‖ = 1 := (om_prim n).norm'_eq_one (by omega)

lemma conj_om_mul (n : ℕ) : (starRingEnd ℂ) (om (n + 1)) * om (n + 1) = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, om_norm]; simp

lemma om_mul_conj (n : ℕ) : om (n + 1) * (starRingEnd ℂ) (om (n + 1)) = 1 := by
  rw [mul_comm]; exact conj_om_mul n

@[simp] lemma conj_om_pow_mul (n m : ℕ) :
    (starRingEnd ℂ) (om (n + 1)) ^ m * om (n + 1) ^ m = 1 := by
  rw [← mul_pow, conj_om_mul, one_pow]

@[simp] lemma om_pow_mul_conj (n m : ℕ) :
    om (n + 1) ^ m * (starRingEnd ℂ) (om (n + 1)) ^ m = 1 := by
  rw [← mul_pow, om_mul_conj, one_pow]

lemma star_om_pow_mul (n m : ℕ) : star (om (n + 1) ^ m) * om (n + 1) ^ m = 1 := by
  rw [star_pow]; exact conj_om_pow_mul n m

lemma om_pow_mul_star (n m : ℕ) : om (n + 1) ^ m * star (om (n + 1) ^ m) = 1 := by
  rw [star_pow]; exact om_pow_mul_conj n m

/-- Character sum: `∑_{s<d} ω^{s a} \overline{ω^{s b}} = d [a = b]` for `a, b < d`. -/
lemma char_sum (n a b : ℕ) (ha : a < n + 1) (hb : b < n + 1) :
    ∑ s : Fin (n + 1), om (n + 1) ^ ((s : ℕ) * a) * star (om (n + 1) ^ ((s : ℕ) * b)) =
      if a = b then ((n + 1 : ℕ) : ℂ) else 0 := by
  set ω := om (n + 1) with hω
  set z : ℂ := ω ^ a * star (ω ^ b) with hz
  have hterm : ∀ s : ℕ, ω ^ (s * a) * star (ω ^ (s * b)) = z ^ s := by
    intro s
    rw [hz, mul_pow, ← star_pow, ← pow_mul, ← pow_mul, mul_comm a s, mul_comm b s]
  have hsum : ∑ s : Fin (n + 1), ω ^ ((s : ℕ) * a) * star (ω ^ ((s : ℕ) * b)) =
      ∑ s ∈ Finset.range (n + 1), z ^ s := by
    rw [← Fin.sum_univ_eq_sum_range (fun s => z ^ s) (n + 1)]
    exact Finset.sum_congr rfl (fun s _ => hterm s)
  rw [hsum]
  have hω1 : ω ^ (n + 1) = 1 := (om_prim n).pow_eq_one
  split_ifs with hab
  · subst hab
    have : z = 1 := by rw [hz]; exact om_pow_mul_star n a
    rw [this]
    simp
  · have hz1 : z ≠ 1 := by
      intro h1
      apply hab
      have h2 : ω ^ a = ω ^ b := by
        have := congrArg (· * ω ^ b) h1
        rw [hz, mul_assoc, star_om_pow_mul, mul_one, one_mul] at this
        exact this
      exact (om_prim n).pow_inj ha hb h2
    have hzd : z ^ (n + 1) = 1 := by
      rw [hz, mul_pow, ← star_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul, pow_mul,
        hω1]
      simp
    rw [geom_sum_eq hz1, hzd, sub_self, zero_div]

/-- The Weyl (clock-and-shift) operator `U_{r,s} = X^r Z^s`, `U_{r,s}|j⟩ = ω^{s j} |j + r⟩`. -/
noncomputable def weyl (n : ℕ) (r s : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => if i = j + r then om (n + 1) ^ ((s : ℕ) * (j : ℕ)) else 0

lemma weyl_unitary_left (n : ℕ) (r s : Fin (n + 1)) : (weyl n r s)ᴴ * weyl n r s = 1 := by
  ext j k
  simp only [mul_apply, conjTranspose_apply, weyl, one_apply]
  have : ∀ i : Fin (n + 1), star (if i = j + r then om (n + 1) ^ ((s : ℕ) * (j : ℕ)) else 0) *
      (if i = k + r then om (n + 1) ^ ((s : ℕ) * (k : ℕ)) else 0) =
      if i = j + r then (if j = k then 1 else 0) else 0 := by
    intro i
    by_cases h1 : i = j + r
    · subst h1
      by_cases h2 : j = k
      · subst h2
        simp only [if_true]
        exact star_om_pow_mul n _
      · have h3 : ¬ (j + r = k + r) := fun h => h2 (add_right_cancel h)
        rw [if_pos rfl, if_neg h3, if_pos rfl, if_neg h2, mul_zero]
    · rw [if_neg h1, if_neg h1, star_zero, zero_mul]
  rw [Finset.sum_congr rfl (fun i _ => this i)]
  rw [Finset.sum_ite_eq']
  simp

lemma weyl_unitary_right (n : ℕ) (r s : Fin (n + 1)) : weyl n r s * (weyl n r s)ᴴ = 1 :=
  mul_eq_one_comm.mp (weyl_unitary_left n r s)

/-- Entries of `U A U†` for the Weyl operator. -/
lemma weyl_conj_apply (n : ℕ) (r s : Fin (n + 1)) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (i l : Fin (n + 1)) :
    (weyl n r s * A * (weyl n r s)ᴴ) i l =
      om (n + 1) ^ ((s : ℕ) * ((i - r : Fin (n + 1)) : ℕ)) * A (i - r) (l - r) *
        star (om (n + 1) ^ ((s : ℕ) * ((l - r : Fin (n + 1)) : ℕ))) := by
  have h1 : ∀ j : Fin (n + 1), (i = j + r) ↔ (j = i - r) := by
    intro j; constructor
    · intro h; rw [h]; simp
    · intro h; rw [h]; simp
  have h2 : ∀ k : Fin (n + 1), (l = k + r) ↔ (k = l - r) := by
    intro k; constructor
    · intro h; rw [h]; simp
    · intro h; rw [h]; simp
  have hrow : ∀ k : Fin (n + 1), (weyl n r s * A) i k =
      om (n + 1) ^ ((s : ℕ) * ((i - r : Fin (n + 1)) : ℕ)) * A (i - r) k := by
    intro k
    rw [mul_apply]
    have : ∀ j : Fin (n + 1), weyl n r s i j * A j k =
        if j = i - r then om (n + 1) ^ ((s : ℕ) * (j : ℕ)) * A j k else 0 := by
      intro j
      unfold weyl
      by_cases hj : j = i - r
      · rw [if_pos ((h1 j).2 hj), if_pos hj]
      · rw [if_neg (fun h => hj ((h1 j).1 h)), if_neg hj, zero_mul]
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_ite_eq']
    simp
  rw [mul_apply]
  have : ∀ k : Fin (n + 1), (weyl n r s * A) i k * (weyl n r s)ᴴ k l =
      if k = l - r then om (n + 1) ^ ((s : ℕ) * ((i - r : Fin (n + 1)) : ℕ)) * A (i - r) k *
        star (om (n + 1) ^ ((s : ℕ) * (k : ℕ))) else 0 := by
    intro k
    rw [hrow, conjTranspose_apply]
    unfold weyl
    by_cases hk : k = l - r
    · rw [if_pos ((h2 k).2 hk), if_pos hk]
    · rw [if_neg (fun h => hk ((h2 k).1 h)), if_neg hk, star_zero, mul_zero]
  rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_ite_eq']
  simp

/-- The twirl identity `∑_{r,s} U_{r,s} A U_{r,s}† = d tr(A) 1` (Eq. (242)). -/
lemma weyl_twirl (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), weyl n r s * A * (weyl n r s)ᴴ =
      (((n + 1 : ℕ) : ℂ) * A.trace) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  ext i l
  simp only [Matrix.sum_apply, weyl_conj_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
  have hs : ∀ r : Fin (n + 1), ∑ s : Fin (n + 1),
      om (n + 1) ^ ((s : ℕ) * ((i - r : Fin (n + 1)) : ℕ)) * A (i - r) (l - r) *
        star (om (n + 1) ^ ((s : ℕ) * ((l - r : Fin (n + 1)) : ℕ))) =
      A (i - r) (l - r) * (if i = l then ((n + 1 : ℕ) : ℂ) else 0) := by
    intro r
    have := char_sum n ((i - r : Fin (n + 1)) : ℕ) ((l - r : Fin (n + 1)) : ℕ)
      (Fin.isLt _) (Fin.isLt _)
    have hiff : (((i - r : Fin (n + 1)) : ℕ) = ((l - r : Fin (n + 1)) : ℕ)) ↔ i = l := by
      rw [Fin.val_inj, sub_left_inj]
    simp only [hiff] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  rw [Finset.sum_congr rfl (fun r _ => hs r)]
  by_cases hil : i = l
  · subst hil
    simp only [if_true, Matrix.trace, Matrix.diag]
    have hsub : ∑ r : Fin (n + 1), A (i - r) (i - r) = ∑ j, A j j :=
      Equiv.sum_comp (Equiv.subLeft i) (fun j => A j j)
    rw [← Finset.sum_mul, hsub, mul_comm, mul_one]
  · simp [hil]

/-- `⟨Φ_d| A ⊗ B |Φ_d⟩ = (1/d) Σ_{i,k} A_{ki} B_{ki} = (1/d) tr(Aᵀ B)` (Eq. (246)). -/
lemma maxEnt_trace (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    (ObliviousRSP.maxEnt (Fin d) * (A ⊗ₖ B)).trace =
      ((d : ℂ))⁻¹ * ∑ i : Fin d, ∑ k : Fin d, A k i * B k i := by
  simp only [Matrix.trace, Matrix.diag, mul_apply, ObliviousRSP.maxEnt, Matrix.of_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Fintype.card_fin]
  simp [ite_and, Finset.mul_sum]

/-- The `d²` Weyl operators indexed by `k ∈ [d²]`, `k ↔ (r, s)`. -/
noncomputable def W (n : ℕ) (k : Fin ((n + 1) * (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  weyl n (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

lemma W_left (n : ℕ) (k : Fin ((n + 1) * (n + 1))) : (W n k)ᴴ * W n k = 1 :=
  weyl_unitary_left _ _ _

lemma W_right (n : ℕ) (k : Fin ((n + 1) * (n + 1))) : W n k * (W n k)ᴴ = 1 :=
  weyl_unitary_right _ _ _

lemma W_twirl (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∑ k, W n k * A * (W n k)ᴴ = (((n + 1 : ℕ) : ℂ) * A.trace) • (1 : Matrix _ _ ℂ) := by
  rw [← weyl_twirl n A, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp finProdFinEquiv.symm (fun p => weyl n p.1 p.2 * A * (weyl n p.1 p.2)ᴴ)

/-- Alice's POVM elements `E^ρ_k = (1/d) (U_k ρ U_k†)ᵀ` (Eq. (244)). -/
noncomputable def aliceMat (n : ℕ) (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (k : Fin ((n + 1) * (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (((n + 1 : ℕ) : ℂ))⁻¹ • (W n k * ρ * (W n k)ᴴ)ᵀ

lemma inv_nonneg_c (n : ℕ) : (0 : ℂ) ≤ (((n + 1 : ℕ) : ℂ))⁻¹ := by
  have : (((n + 1 : ℕ) : ℂ))⁻¹ = (((((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  exact Complex.zero_le_real.mpr (by positivity)

lemma alice_isPOVM (n : ℕ) (ρ : State (n + 1)) : FuchsVdGraaf.IsPOVM (aliceMat n ρ.1) := by
  refine ⟨fun k => ?_, ?_⟩
  · exact ((ρ.2.1.mul_mul_conjTranspose_same (W n k)).transpose).smul (inv_nonneg_c n)
  · have hd : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    calc ∑ k, aliceMat n ρ.1 k
        = (((n + 1 : ℕ) : ℂ))⁻¹ • (∑ k, W n k * ρ.1 * (W n k)ᴴ)ᵀ := by
          simp only [aliceMat]; rw [Matrix.transpose_sum, Finset.smul_sum]
      _ = 1 := by
          rw [W_twirl, ρ.2.2, mul_one, transpose_smul, transpose_one, smul_smul,
            inv_mul_cancel₀ hd, one_smul]

/-- Alice's measurement `E^ρ`, a `d²`-outcome POVM. -/
noncomputable def alicePOVM (n : ℕ) (ρ : State (n + 1)) : POVM (n + 1) ((n + 1) * (n + 1)) :=
  ⟨aliceMat n ρ.1, alice_isPOVM n ρ⟩

/-- Bob's conjugated measurement `M^{(k)} = {U_k M_b U_k†}` (Eq. (248)). -/
noncomputable def bobPOVM (n m : ℕ) (k : Fin ((n + 1) * (n + 1))) (M : POVM (n + 1) m) :
    POVM (n + 1) m :=
  ⟨fun b => W n k * M.1 b * (W n k)ᴴ,
    ⟨fun b => (M.2.1 b).mul_mul_conjTranspose_same _, by
      rw [← Finset.sum_mul, ← Finset.mul_sum, M.2.2, Matrix.mul_one, W_right]⟩⟩

lemma alice_meas (n : ℕ) : Measurable (alicePOVM n) := by
  apply Continuous.measurable
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  have hc : Continuous (fun ρ : State (n + 1) => W n k * ρ.1 * (W n k)ᴴ) :=
    (continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const
  exact hc.matrix_transpose.const_smul ((((n + 1 : ℕ) : ℂ))⁻¹)

lemma bob_meas (n m : ℕ) (k : Fin ((n + 1) * (n + 1))) : Measurable (bobPOVM n m k) := by
  apply Continuous.measurable
  apply Continuous.subtype_mk
  apply continuous_pi
  intro b
  have hc : Continuous (fun M : POVM (n + 1) m => M.1 b) :=
    (continuous_apply b).comp continuous_subtype_val
  exact (continuous_const.matrix_mul hc).matrix_mul continuous_const

universe u

lemma pA_le_one {dA dB dC : ℕ} {ρAB : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (S : BellSim.{u} dA dB dC ρAB) {nA : ℕ} (h : 1 ≤ nA) (a : Fin nA) (c : Fin dC)
    (MA : POVM dA nA) (l : S.Λ) : S.pA nA a c MA l ≤ 1 := by
  calc S.pA nA a c MA l ≤ ∑ c', S.pA nA a c' MA l :=
        Finset.single_le_sum (f := fun c' => S.pA nA a c' MA l)
          (fun c' _ => S.pA_nonneg nA h a c' MA l) (Finset.mem_univ c)
    _ ≤ ∑ a', ∑ c', S.pA nA a' c' MA l :=
        Finset.single_le_sum (f := fun a' => ∑ c', S.pA nA a' c' MA l)
          (fun a' _ => Finset.sum_nonneg (fun c' _ => S.pA_nonneg nA h a' c' MA l))
          (Finset.mem_univ a)
    _ = 1 := S.pA_sum nA h MA l

lemma pB_le_one {dA dB dC : ℕ} {ρAB : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (S : BellSim.{u} dA dB dC ρAB) {nB : ℕ} (h : 1 ≤ nB) (b : Fin nB) (MB : POVM dB nB)
    (c : Fin dC) (l : S.Λ) : S.pB nB b MB c l ≤ 1 := by
  calc S.pB nB b MB c l ≤ ∑ b', S.pB nB b' MB c l :=
        Finset.single_le_sum (f := fun b' => S.pB nB b' MB c l)
          (fun b' _ => S.pB_nonneg nB h b' MB c l) (Finset.mem_univ b)
    _ = 1 := S.pB_sum nB h MB c l

lemma integrable_term {dA dB dC : ℕ} {ρAB : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (S : BellSim.{u} dA dB dC ρAB) {nA nB : ℕ} (hA : 1 ≤ nA) (hB : 1 ≤ nB)
    (MA : POVM dA nA) (MB : POVM dB nB) (a : Fin nA) (b : Fin nB) :
    Integrable (fun l => ∑ c, S.pA nA a c MA l * S.pB nB b MB c l) S.μ := by
  refine integrable_finsetSum _ (fun c _ => ?_)
  have hmA : Measurable (fun l => S.pA nA a c MA l) :=
    (S.pA_meas nA hA a c).comp (measurable_const.prodMk measurable_id)
  have hmB : Measurable (fun l => S.pB nB b MB c l) :=
    (S.pB_meas nB hB b c).comp (measurable_const.prodMk measurable_id)
  refine Integrable.mono' (integrable_const (1 : ℝ)) (hmA.mul hmB).aestronglyMeasurable
    (ae_of_all _ (fun l => ?_))
  have h1 := S.pA_nonneg nA hA a c MA l
  have h2 := S.pB_nonneg nB hB b MB c l
  have h3 := pA_le_one S hA a c MA l
  have h4 := pB_le_one S hB b MB c l
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2)]
  nlinarith

lemma trace_term (n m : ℕ) (ρ : State (n + 1)) (M : POVM (n + 1) m) (b : Fin m)
    (k : Fin ((n + 1) * (n + 1))) :
    (ObliviousRSP.maxEnt (Fin (n + 1)) * ((alicePOVM n ρ).1 k ⊗ₖ (bobPOVM n m k M).1 b)).trace =
      ((((n + 1 : ℕ) : ℂ))⁻¹ * (((n + 1 : ℕ) : ℂ))⁻¹) * (ρ.1 * M.1 b).trace := by
  rw [maxEnt_trace]
  have hsum : ∀ (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (c : ℂ),
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (c • Xᵀ) j i * Y j i = c * (X * Y).trace := by
    intro X Y c
    simp only [Matrix.smul_apply, transpose_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
      mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have hXY : (W n k * ρ.1 * (W n k)ᴴ) * (W n k * M.1 b * (W n k)ᴴ) =
      W n k * (ρ.1 * M.1 b) * (W n k)ᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W n k)ᴴ (W n k), W_left, Matrix.one_mul]
  have htr : (W n k * (ρ.1 * M.1 b) * (W n k)ᴴ).trace = (ρ.1 * M.1 b).trace := by
    rw [Matrix.trace_mul_cycle, W_left, Matrix.one_mul]
  have := hsum (W n k * ρ.1 * (W n k)ᴴ) (W n k * M.1 b * (W n k)ᴴ) ((((n + 1 : ℕ) : ℂ))⁻¹)
  simp only [alicePOVM, bobPOVM, aliceMat] at this ⊢
  rw [this, hXY, htr, Nat.cast_add, Nat.cast_one]
  ring

/-- The classical simulation of quantum communication obtained from a simulation of `|Φ_d⟩`
(Eqs. (252)–(253)). -/
noncomputable def build {n dC : ℕ}
    (S : BellSim.{u} (n + 1) (n + 1) dC (ObliviousRSP.maxEnt (Fin (n + 1)))) :
    ClassicalSim.{u} (n + 1) (((n + 1) * (n + 1)) * dC) where
  Λ := S.Λ
  μ := S.μ
  pA := fun c ρ l => S.pA ((n + 1) * (n + 1)) (finProdFinEquiv.symm c).1
    (finProdFinEquiv.symm c).2 (alicePOVM n ρ) l
  pB := fun m b M c l => S.pB m b (bobPOVM n m (finProdFinEquiv.symm c).1 M)
    (finProdFinEquiv.symm c).2 l
  pA_nonneg := fun c ρ l => S.pA_nonneg _ (Nat.one_le_iff_ne_zero.mpr (by positivity)) _ _ _ _
  pA_sum := by
    intro ρ l
    have := S.pA_sum _ (Nat.one_le_iff_ne_zero.mpr (by positivity)) (alicePOVM n ρ) l
    rw [← Fintype.sum_prod_type'] at this
    rw [← this]
    exact Equiv.sum_comp finProdFinEquiv.symm
      (fun x => S.pA ((n + 1) * (n + 1)) x.1 x.2 (alicePOVM n ρ) l)
  pB_nonneg := fun m hm b M c l => S.pB_nonneg m hm _ _ _ _
  pB_sum := fun m hm M c l => S.pB_sum m hm _ _ _
  pA_meas := fun c => (S.pA_meas _ (Nat.one_le_iff_ne_zero.mpr (by positivity)) _ _).comp
    (((alice_meas n).comp measurable_fst).prodMk measurable_snd)
  pB_meas := fun m hm b c => (S.pB_meas m hm b _).comp
    (((bob_meas n m _).comp measurable_fst).prodMk measurable_snd)
  exact := by
    intro m hm ρ M b
    have hK : 1 ≤ (n + 1) * (n + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsplit : ∀ l : S.Λ,
        (∑ c : Fin (((n + 1) * (n + 1)) * dC),
          S.pA ((n + 1) * (n + 1)) (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2
            (alicePOVM n ρ) l *
          S.pB m b (bobPOVM n m (finProdFinEquiv.symm c).1 M) (finProdFinEquiv.symm c).2 l) =
        ∑ k : Fin ((n + 1) * (n + 1)), ∑ c : Fin dC,
          S.pA ((n + 1) * (n + 1)) k c (alicePOVM n ρ) l * S.pB m b (bobPOVM n m k M) c l := by
      intro l
      rw [← Fintype.sum_prod_type']
      exact Equiv.sum_comp finProdFinEquiv.symm
        (fun x => S.pA ((n + 1) * (n + 1)) x.1 x.2 (alicePOVM n ρ) l *
          S.pB m b (bobPOVM n m x.1 M) x.2 l)
    show (ρ.1 * M.1 b).trace = ((∫ l, (∑ c : Fin (((n + 1) * (n + 1)) * dC),
          S.pA ((n + 1) * (n + 1)) (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2
            (alicePOVM n ρ) l *
          S.pB m b (bobPOVM n m (finProdFinEquiv.symm c).1 M) (finProdFinEquiv.symm c).2 l)
          ∂S.μ : ℝ) : ℂ)
    simp_rw [hsplit]
    rw [integral_finsetSum _ (fun k _ => integrable_term S hK hm (alicePOVM n ρ)
      (bobPOVM n m k M) k b), Complex.ofReal_sum]
    rw [Finset.sum_congr rfl (fun k _ =>
      (S.exact _ hK m hm (alicePOVM n ρ) (bobPOVM n m k M) k b).symm)]
    rw [Finset.sum_congr rfl (fun k _ => trace_term n m ρ M b k)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    push_cast
    push_cast at hd
    field_simp

end PropC2

open PropC2

universe u

theorem solution (d : ℕ) (hd : 2 ≤ d) (dC : ℕ)
    (h : SimBell.{u} d d dC (ObliviousRSP.maxEnt (Fin d))) :
    ∃ dC' : ℕ, dC' ≤ d ^ 2 * dC ∧ Sim.{u} d dC' := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨S⟩ := h
  exact ⟨((n + 1) * (n + 1)) * dC, by rw [sq], ⟨build S⟩⟩
