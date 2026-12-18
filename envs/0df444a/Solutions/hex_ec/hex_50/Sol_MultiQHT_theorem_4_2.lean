-- Prove2me | solution 1 for MultiQHT.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:39:51.6995+00:00
-- url     : https://prove2.me/submissions/6a2ad568-44e8-49f8-a592-9fcefcbd232e

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_10.hex_74.Def_QChernoff_Trace_Power
import Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators
import Theorems.hex_a2.hex_43.Thm_MultiQHT_proposition_B_1


/-! Hilbert–Schmidt and positive-trace library reused from the accepted proof of
`QChernoff.Trace.theorem_1` (namespace `QCT`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped ENNReal NNReal InnerProductSpace ComplexOrder

namespace QCT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- ENNReal Hilbert-Schmidt square sum of `Z` in the basis `b`. -/
noncomputable def hsSq {ι : Type*} (b : HilbertBasis ι ℂ H) (Z : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i, ((‖Z (b i)‖₊ : ℝ≥0∞)) ^ 2

/-- Parseval in ENNReal form. -/
lemma parseval_enn {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    ∑' i, ((‖⟪b i, x⟫_ℂ‖₊ : ℝ≥0∞)) ^ 2 = ((‖x‖₊ : ℝ≥0∞)) ^ 2 := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  have h2 : HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    simpa [b.repr_apply_apply, LinearIsometryEquiv.norm_map] using h
  have h3 : HasSum (fun i => ‖⟪b i, x⟫_ℂ‖₊ ^ 2) (‖x‖₊ ^ 2) := by
    rw [← NNReal.hasSum_coe]; simpa using h2
  have h4 := ENNReal.hasSum_coe.mpr h3
  simpa [ENNReal.coe_pow] using h4.tsum_eq

/-- Swap lemma: the HS square sum of `Z` in `b` equals that of `Z†` in `b'`. -/
lemma hsSq_adjoint {ι κ : Type*} (b : HilbertBasis ι ℂ H) (b' : HilbertBasis κ ℂ H)
    (Z : H →L[ℂ] H) : hsSq b Z = hsSq b' (ContinuousLinearMap.adjoint Z) := by
  unfold hsSq
  calc ∑' i, ((‖Z (b i)‖₊ : ℝ≥0∞)) ^ 2
      = ∑' i, ∑' j, ((‖⟪b' j, Z (b i)⟫_ℂ‖₊ : ℝ≥0∞)) ^ 2 := by
        congr 1; ext i; rw [parseval_enn b']
    _ = ∑' j, ∑' i, ((‖⟪b' j, Z (b i)⟫_ℂ‖₊ : ℝ≥0∞)) ^ 2 := ENNReal.tsum_comm
    _ = ∑' j, ∑' i, ((‖⟪b i, ContinuousLinearMap.adjoint Z (b' j)⟫_ℂ‖₊ : ℝ≥0∞)) ^ 2 := by
        congr 1; ext j; congr 1; ext i
        rw [ContinuousLinearMap.adjoint_inner_right]
        congr 2; exact NNReal.eq (norm_inner_symm _ _)
    _ = ∑' j, ((‖ContinuousLinearMap.adjoint Z (b' j)‖₊ : ℝ≥0∞)) ^ 2 := by
        congr 1; ext j; rw [parseval_enn b]

/-- Basis independence of the HS square sum. -/
lemma hsSq_basis {ι κ : Type*} (b : HilbertBasis ι ℂ H) (b' : HilbertBasis κ ℂ H)
    (Z : H →L[ℂ] H) : hsSq b Z = hsSq b' Z := by
  rw [hsSq_adjoint b b' Z, hsSq_adjoint b' b' (ContinuousLinearMap.adjoint Z),
    ContinuousLinearMap.adjoint_adjoint]

/-- T2: the diagonal of a positive operator is a square norm of its square root. -/
lemma re_inner_eq_sqrt {C : H →L[ℂ] H} (hC : 0 ≤ C) (x : H) :
    RCLike.re ⟪x, C x⟫_ℂ = ‖CFC.sqrt C x‖ ^ 2 := by
  have hs : IsSelfAdjoint (CFC.sqrt C) := (CFC.sqrt_nonneg C).isSelfAdjoint
  have hC' : C = CFC.sqrt C * CFC.sqrt C := (CFC.sqrt_mul_sqrt_self C hC).symm
  conv_lhs => rw [hC']
  rw [ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.adjoint_inner_left, hs.adjoint_eq]
  exact inner_self_eq_norm_sq _

/-- The positive trace `tau_b(C) = sum ||sqrt C b_i||^2` in `[0, top]`. -/
noncomputable def tau {ι : Type*} (b : HilbertBasis ι ℂ H) (C : H →L[ℂ] H) : ℝ≥0∞ :=
  hsSq b (CFC.sqrt C)

lemma tau_basis {ι κ : Type*} (b : HilbertBasis ι ℂ H) (b' : HilbertBasis κ ℂ H)
    (C : H →L[ℂ] H) : tau b C = tau b' C := hsSq_basis b b' _

/-- T2': diagonal monotonicity in the Loewner order. -/
lemma re_inner_mono {C C' : H →L[ℂ] H} (h : C ≤ C') (x : H) :
    RCLike.re ⟪x, C x⟫_ℂ ≤ RCLike.re ⟪x, C' x⟫_ℂ := by
  have hp : (C' - C).IsPositive := (ContinuousLinearMap.le_def C C').mp h
  have := hp.re_inner_nonneg_right x
  simp only [ContinuousLinearMap.sub_apply, inner_sub_right, map_sub] at this
  linarith

/-! Stage 2: the diagonal positive trace `tauD` and the operator-monotone chain. -/

/-- Diagonal positive trace: `sum ofReal (re <b_i, C b_i>)`. -/
noncomputable def tauD {ι : Type*} (b : HilbertBasis ι ℂ H) (C : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (RCLike.re ⟪b i, C (b i)⟫_ℂ)

lemma re_inner_star_mul (Z : H →L[ℂ] H) (x : H) :
    RCLike.re ⟪x, (star Z * Z) x⟫_ℂ = ‖Z x‖ ^ 2 := by
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq _

lemma ofReal_sq_norm (x : H) : ENNReal.ofReal (‖x‖ ^ 2) = ((‖x‖₊ : ℝ≥0∞)) ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]

lemma tauD_star_mul {ι : Type*} (b : HilbertBasis ι ℂ H) (Z : H →L[ℂ] H) :
    tauD b (star Z * Z) = hsSq b Z := by
  unfold tauD hsSq
  congr 1; ext i; rw [re_inner_star_mul, ofReal_sq_norm]

lemma tauD_star_comm {ι : Type*} (b : HilbertBasis ι ℂ H) (Z : H →L[ℂ] H) :
    tauD b (star Z * Z) = tauD b (Z * star Z) := by
  have h : Z * star Z = star (star Z) * star Z := by rw [star_star]
  rw [h, tauD_star_mul, tauD_star_mul, hsSq_adjoint b b Z, ContinuousLinearMap.star_eq_adjoint]

lemma eq_star_sqrt {C : H →L[ℂ] H} (hC : 0 ≤ C) : C = star (CFC.sqrt C) * CFC.sqrt C := by
  rw [(CFC.sqrt_nonneg C).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self C hC]

lemma tauD_basis {ι κ : Type*} (b : HilbertBasis ι ℂ H) (b' : HilbertBasis κ ℂ H)
    {C : H →L[ℂ] H} (hC : 0 ≤ C) : tauD b C = tauD b' C := by
  rw [eq_star_sqrt hC, tauD_star_mul, tauD_star_mul, hsSq_basis]

lemma re_inner_nonneg {C : H →L[ℂ] H} (hC : 0 ≤ C) (x : H) : 0 ≤ RCLike.re ⟪x, C x⟫_ℂ := by
  have := re_inner_mono hC x
  simpa using this

lemma tauD_add {ι : Type*} (b : HilbertBasis ι ℂ H) {C C' : H →L[ℂ] H} (hC : 0 ≤ C)
    (hC' : 0 ≤ C') : tauD b (C + C') = tauD b C + tauD b C' := by
  unfold tauD
  rw [← ENNReal.tsum_add]
  congr 1; ext i
  rw [ContinuousLinearMap.add_apply, inner_add_right, map_add,
    ENNReal.ofReal_add (re_inner_nonneg hC _) (re_inner_nonneg hC' _)]

lemma tauD_mono {ι : Type*} (b : HilbertBasis ι ℂ H) {C C' : H →L[ℂ] H} (h : C ≤ C') :
    tauD b C ≤ tauD b C' :=
  ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (re_inner_mono h _)

lemma tauD_conj_swap {ι : Type*} (b : HilbertBasis ι ℂ H) {x y : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    tauD b (x * (y * y) * x) = tauD b (y * (x * x) * y) := by
  have h := tauD_star_comm b (y * x)
  rw [star_mul, hx.star_eq, hy.star_eq] at h
  simpa only [mul_assoc] using h

lemma conj_nonneg' {x y : H →L[ℂ] H} (hx : IsSelfAdjoint x) (hy : 0 ≤ y) : 0 ≤ x * y * x := by
  simpa [hx.star_eq] using star_left_conjugate_nonneg hy x

lemma conj_le' {x y z : H →L[ℂ] H} (hx : IsSelfAdjoint x) (h : y ≤ z) :
    x * y * x ≤ x * z * x := by
  simpa [hx.star_eq] using star_left_conjugate_le_conjugate h x

lemma rpow_add_pos {a : H →L[ℂ] H} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    a ^ (x + y) = a ^ x * a ^ y := by
  lift x to ℝ≥0 using hx.le
  lift y to ℝ≥0 using hy.le
  have hx' : (0 : ℝ≥0) < x := by exact_mod_cast hx
  have hy' : (0 : ℝ≥0) < y := by exact_mod_cast hy
  rw [← NNReal.coe_add, ← CFC.nnrpow_eq_rpow (add_pos hx' hy'), ← CFC.nnrpow_eq_rpow hx',
    ← CFC.nnrpow_eq_rpow hy', CFC.nnrpow_add hx' hy']

lemma rpow_sandwich {a : H →L[ℂ] H} (ha : 0 ≤ a) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : s + t = 1) : a = a ^ (s / 2) * a ^ t * a ^ (s / 2) := by
  have h1 : (1 : ℝ) = s / 2 + t + s / 2 := by linarith
  conv_lhs => rw [← CFC.rpow_one a ha, h1, rpow_add_pos (by positivity) (by positivity),
    rpow_add_pos (by positivity) ht]

lemma rpow_half_sq {a : H →L[ℂ] H} {s : ℝ} (hs : 0 < s) : a ^ s = a ^ (s / 2) * a ^ (s / 2) := by
  rw [← rpow_add_pos (by positivity) (by positivity)]; congr 1; ring

open QAlgorithms.Papers.Independent.Next46.P02 in
lemma modulus_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) : hilbertOperatorModulus A = A := by
  have hsa' : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  have hsa : ContinuousLinearMap.adjoint A = A := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hsa'.star_eq
  have hAA : (ContinuousLinearMap.adjoint A).comp A = A * A := by rw [hsa]; rfl
  have hApos : A.IsPositive := by simpa using (ContinuousLinearMap.le_def 0 A).mp hA
  unfold hilbertOperatorModulus hilbertPositiveSqrt
  rw [hsa]
  by_cases h0 : A.comp A = 0
  · rw [if_pos h0]
    have : star A * A = 0 := by rw [hsa'.star_eq]; exact h0
    exact ((CStarRing.star_mul_self_eq_zero_iff A).mp this).symm
  · rw [if_neg h0]
    have hex : ∃ B : H →L[ℂ] H, B.IsPositive ∧ B.comp B = A.comp A := ⟨A, hApos, rfl⟩
    rw [dif_pos hex]
    obtain ⟨hXp, hXX⟩ := Classical.choose_spec hex
    have hX0 : 0 ≤ Classical.choose hex := by
      rw [ContinuousLinearMap.le_def]; simpa using hXp
    have h1 : CFC.sqrt (Classical.choose hex * Classical.choose hex) = Classical.choose hex :=
      CFC.sqrt_mul_self _ hX0
    have h2 : CFC.sqrt (A * A) = A := CFC.sqrt_mul_self _ hA
    have h3 : Classical.choose hex * Classical.choose hex = A * A := hXX
    rw [← h1, h3, h2]

open QAlgorithms.Papers.Independent.Next46.P02 in
lemma tauD_ref_ne_top {A : H →L[ℂ] H} (hA : 0 ≤ A) (htr : IsModulusTraceClass A) :
    tauD (referenceBasis (F := ℂ) (H := H)) A ≠ ⊤ := by
  unfold IsModulusTraceClass basisDiagonal at htr
  rw [modulus_of_nonneg hA] at htr
  unfold tauD
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => re_inner_nonneg hA _) htr]
  exact ENNReal.ofReal_ne_top

/-! Stage 4: Hilbert-Schmidt trace swap (complex), basis independence. -/

lemma sq_summable_of_hs {ι κ : Type*} (b : HilbertBasis ι ℂ H) (b' : HilbertBasis κ ℂ H)
    (Z : H →L[ℂ] H) (hZ : hsSq b Z ≠ ⊤) :
    Summable (fun p : ι × κ => ‖⟪b' p.2, Z (b p.1)⟫_ℂ‖ ^ 2) := by
  have h1 : ∑' p : ι × κ, (((‖⟪b' p.2, Z (b p.1)⟫_ℂ‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) = hsSq b Z := by
    rw [ENNReal.tsum_prod']
    unfold hsSq
    refine tsum_congr (fun i => ?_)
    rw [← parseval_enn b' (Z (b i))]
    exact tsum_congr (fun j => ENNReal.coe_pow _ _)
  have h2 : Summable (fun p : ι × κ => ‖⟪b' p.2, Z (b p.1)⟫_ℂ‖₊ ^ 2) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable, h1]; exact hZ
  have h3 := NNReal.summable_coe.mpr h2
  simpa using h3

lemma norm_mul_le_half {a c : ℂ} : ‖a * c‖ ≤ (‖a‖ ^ 2 + ‖c‖ ^ 2) / 2 := by
  rw [norm_mul]
  nlinarith [sq_nonneg (‖a‖ - ‖c‖)]

/-- HS trace swap: if `U†` and `V` are Hilbert-Schmidt, the diagonal of `U V` in `b` and of
`V U` in `b'` are summable with the same sum. -/
theorem trace_swap {ι κ : Type*} (b : HilbertBasis ι ℂ H) (b' : HilbertBasis κ ℂ H)
    (U V : H →L[ℂ] H) (hU : hsSq b (ContinuousLinearMap.adjoint U) ≠ ⊤) (hV : hsSq b V ≠ ⊤) :
    HasSum (fun i => ⟪b i, (U * V) (b i)⟫_ℂ) (∑' j, ⟪b' j, (V * U) (b' j)⟫_ℂ) ∧
    HasSum (fun j => ⟪b' j, (V * U) (b' j)⟫_ℂ) (∑' j, ⟪b' j, (V * U) (b' j)⟫_ℂ) := by
  set U' := ContinuousLinearMap.adjoint U with hU'def
  let f : ι × κ → ℂ := fun p => ⟪U' (b p.1), b' p.2⟫_ℂ * ⟪b' p.2, V (b p.1)⟫_ℂ
  have hsU := sq_summable_of_hs b b' U' hU
  have hsV := sq_summable_of_hs b b' V hV
  have hb : Summable (fun p : ι × κ =>
      (‖⟪b' p.2, U' (b p.1)⟫_ℂ‖ ^ 2 + ‖⟪b' p.2, V (b p.1)⟫_ℂ‖ ^ 2) / 2) :=
    (hsU.add hsV).div_const 2
  have hle : ∀ p : ι × κ, ‖⟪U' (b p.1), b' p.2⟫_ℂ * ⟪b' p.2, V (b p.1)⟫_ℂ‖ ≤
      (‖⟪b' p.2, U' (b p.1)⟫_ℂ‖ ^ 2 + ‖⟪b' p.2, V (b p.1)⟫_ℂ‖ ^ 2) / 2 := by
    intro p
    have := norm_mul_le_half (a := ⟪U' (b p.1), b' p.2⟫_ℂ) (c := ⟪b' p.2, V (b p.1)⟫_ℂ)
    rwa [norm_inner_symm (U' (b p.1)) (b' p.2)] at this
  have hf : Summable f :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun p => norm_nonneg _) hle hb)
  have hrow : ∀ i, HasSum (fun j => f (i, j)) ⟪b i, (U * V) (b i)⟫_ℂ := by
    intro i
    have := b'.hasSum_inner_mul_inner (U' (b i)) (V (b i))
    rw [ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.adjoint_inner_left]
    exact this
  have hcol : ∀ j, HasSum (fun i => f (i, j)) ⟪b' j, (V * U) (b' j)⟫_ℂ := by
    intro j
    have := b.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint V (b' j)) (U (b' j))
    rw [ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.adjoint_inner_left]
    have e : (fun i => f (i, j)) = fun i =>
        ⟪ContinuousLinearMap.adjoint V (b' j), b i⟫_ℂ * ⟪b i, U (b' j)⟫_ℂ := by
      funext i
      show ⟪U' (b i), b' j⟫_ℂ * ⟪b' j, V (b i)⟫_ℂ = _
      rw [hU'def, ContinuousLinearMap.adjoint_inner_left U (b' j) (b i),
        ContinuousLinearMap.adjoint_inner_left V (b i) (b' j), mul_comm]
    rw [e]; exact this
  have hS := hf.hasSum
  have h1 := hS.prod_fiberwise hrow
  have hS' : HasSum (fun q : κ × ι => f q.swap) (∑' p, f p) :=
    (Equiv.prodComm κ ι).hasSum_iff.mpr hS
  have h2 := hS'.prod_fiberwise (fun j => hcol j)
  rw [h2.tsum_eq]
  exact ⟨h1, h2⟩

/-! Stage 5: eigenvectors of `A` are eigenvectors of `A ^ r`. -/

lemma rpow_apply_eigen {A : H →L[ℂ] H} (hA : 0 ≤ A) {e : H} {μ : ℂ} (he : A e = μ • e)
    (r : ℝ) : ∃ c : ℂ, (A ^ r) e = c • e := by
  by_cases he0 : e = 0
  · exact ⟨0, by simp [he0]⟩
  have hsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  have hsym : ∀ x y : H, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := fun x y => hsa.isSymmetric x y
  have hee : ⟪e, e⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr he0
  have hμ : (starRingEnd ℂ) μ = μ := by
    have h1 := hsym e e
    rw [he, inner_smul_left, inner_smul_right] at h1
    exact mul_right_cancel₀ hee h1
  let Q : H →L[ℂ] H := (innerSL ℂ e).smulRight e
  have hQ : ∀ x, Q x = ⟪e, x⟫_ℂ • e := fun x => by simp [Q]
  have hcomm : Commute A Q := by
    show A * Q = Q * A
    ext x
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hQ, hQ, map_smul, he,
      ← hsym, he, inner_smul_left, hμ, smul_smul, mul_comm]
  have hc : Commute (A ^ r) Q := by rw [CFC.rpow_def]; exact hcomm.cfc_nnreal _
  refine ⟨⟪e, (A ^ r) e⟫_ℂ / ⟪e, e⟫_ℂ, ?_⟩
  have h2 := congrArg (fun T : H →L[ℂ] H => T e) hc.eq
  simp only [ContinuousLinearMap.mul_apply, hQ, map_smul] at h2
  rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hee, one_smul]

/-! Stage 6: Hilbert-Schmidt operators are compact. -/

lemma isCompactOperator_to_complex (f : H →L[ℂ] ℂ) : IsCompactOperator f := by
  refine ⟨Metric.closedBall 0 ‖f‖, isCompact_closedBall _ _, ?_⟩
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : H) one_pos) (fun x hx => ?_)
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  have h1 := f.le_opNorm x
  have h2 : ‖x‖ < 1 := by simpa using hx
  nlinarith [norm_nonneg f, norm_nonneg x]

lemma isCompactOperator_rankOne (f : H →L[ℂ] ℂ) (v : H) :
    IsCompactOperator (f.smulRight v) := by
  have h := (isCompactOperator_to_complex f).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ v)
  have he : ⇑(f.smulRight v) = ⇑(ContinuousLinearMap.toSpanSingleton ℂ v) ∘ ⇑f := by
    funext x; simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [he]; exact h

/-- Operator norm controlled by the Hilbert-Schmidt square sum. -/
lemma norm_apply_sq_le_hsSq {ι : Type*} (b : HilbertBasis ι ℂ H) (W : H →L[ℂ] H) (x : H) :
    ((‖W x‖₊ : ℝ≥0∞)) ^ 2 ≤ hsSq b W * ((‖x‖₊ : ℝ≥0∞)) ^ 2 := by
  rw [← parseval_enn b (W x), hsSq_adjoint b b W]
  unfold hsSq
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum (fun i => ?_)
  rw [← ContinuousLinearMap.adjoint_inner_left, ← mul_pow]
  gcongr
  rw [← ENNReal.coe_mul]
  exact_mod_cast nnnorm_inner_le_nnnorm _ _

lemma opNorm_le_of_hsSq {ι : Type*} (b : HilbertBasis ι ℂ H) (W : H →L[ℂ] H) {c : ℝ}
    (hc : 0 ≤ c) (h : hsSq b W ≤ ENNReal.ofReal (c ^ 2)) : ‖W‖ ≤ c := by
  refine W.opNorm_le_bound hc (fun x => ?_)
  have h1 := (norm_apply_sq_le_hsSq b W x).trans (mul_le_mul_of_nonneg_right h (zero_le))
  rw [← ofReal_sq_norm, ← ofReal_sq_norm, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : ‖W x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by rw [mul_pow]; exact h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

/-- Finite-rank truncation of `Z` along the basis `b`. -/
noncomputable def truncOp {ι : Type*} (b : HilbertBasis ι ℂ H) (Z : H →L[ℂ] H) (F : Finset ι) :
    H →L[ℂ] H :=
  ∑ i ∈ F, (innerSL ℂ (b i)).smulRight (Z (b i))

lemma truncOp_compact {ι : Type*} (b : HilbertBasis ι ℂ H) (Z : H →L[ℂ] H) (F : Finset ι) :
    IsCompactOperator (truncOp b Z F) := by
  classical
  unfold truncOp
  induction F using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : H → H))
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, ContinuousLinearMap.coe_add']
    exact (isCompactOperator_rankOne _ _).add ih

lemma truncOp_basis {ι : Type*} [DecidableEq ι] (b : HilbertBasis ι ℂ H) (Z : H →L[ℂ] H)
    (F : Finset ι) (j : ι) :
    (Z - truncOp b Z F) (b j) = if j ∈ F then 0 else Z (b j) := by
  have hF : truncOp b Z F (b j) = if j ∈ F then Z (b j) else 0 := by
    unfold truncOp
    rw [ContinuousLinearMap.sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    simp_rw [orthonormal_iff_ite.mp b.orthonormal, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq']
  rw [ContinuousLinearMap.sub_apply, hF]
  by_cases hj : j ∈ F <;> simp [hj]

lemma tendsto_truncOp {ι : Type*} (b : HilbertBasis ι ℂ H) (Z : H →L[ℂ] H) (hZ : hsSq b Z ≠ ⊤) :
    Filter.Tendsto (truncOp b Z) Filter.atTop (nhds Z) := by
  classical
  have ht := ENNReal.tendsto_tsum_compl_atTop_zero (f := fun i => ((‖Z (b i)‖₊ : ℝ≥0∞)) ^ 2) hZ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((ε / 2) ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [(tendsto_order.1 ht).2 _ hpos] with F hF
  have hhs : hsSq b (Z - truncOp b Z F) ≤ ENNReal.ofReal ((ε / 2) ^ 2) := by
    refine le_of_lt (lt_of_eq_of_lt ?_ hF)
    unfold hsSq
    have hpt : ∀ i, ((‖(Z - truncOp b Z F) (b i)‖₊ : ℝ≥0∞)) ^ 2 =
        Set.indicator {x | x ∉ F} (fun i => ((‖Z (b i)‖₊ : ℝ≥0∞)) ^ 2) i := by
      intro i; rw [truncOp_basis]; by_cases hi : i ∈ F <;> simp [hi]
    simp_rw [hpt]
    exact (tsum_subtype {x | x ∉ F} _).symm
  have := opNorm_le_of_hsSq b _ (by positivity) hhs
  rw [dist_eq_norm, norm_sub_rev]
  linarith

lemma isCompactOperator_of_hs {ι : Type*} (b : HilbertBasis ι ℂ H) (Z : H →L[ℂ] H)
    (hZ : hsSq b Z ≠ ⊤) : IsCompactOperator Z :=
  isCompactOperator_of_tendsto (tendsto_truncOp b Z hZ)
    (Filter.Eventually.of_forall (truncOp_compact b Z))

open QAlgorithms.Papers.Independent.Next46.P02 in
lemma isCompactOperator_of_tauD {A : H →L[ℂ] H} (hA : 0 ≤ A)
    (htr : IsModulusTraceClass A) : IsCompactOperator A := by
  have h := tauD_ref_ne_top hA htr
  rw [eq_star_sqrt hA, tauD_star_mul] at h
  have hc := (isCompactOperator_of_hs _ _ h).clm_comp (star (CFC.sqrt A))
  rw [eq_star_sqrt hA]
  exact hc

/-! Stage 7: eigen Hilbert basis of a compact self-adjoint operator. -/

section Eig
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma exists_eigen_hilbertBasis {A : E →L[ℂ] E} (hsa : IsSelfAdjoint A)
    (hc : IsCompactOperator A) :
    ∃ (κ : Type u) (e : HilbertBasis κ ℂ E), ∀ k, ∃ μ : ℂ, A (e k) = μ • e k := by
  have hT : (A : E →ₗ[ℂ] E).IsSymmetric := fun x y => hsa.isSymmetric x y
  let V : ℂ → Submodule ℂ E := fun μ => Module.End.eigenspace (A : Module.End ℂ E) μ
  have hcl : ∀ μ, IsClosed (V μ : Set E) := by
    intro μ
    have : (V μ : Set E) = {x | A x = μ • x} := by
      ext x; exact Module.End.mem_eigenspace_iff
    rw [this]; exact isClosed_eq A.continuous (continuous_const_smul μ)
  have hcs : ∀ μ, CompleteSpace (V μ) := fun μ => (hcl μ).completeSpace_coe
  have hbot := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hT
  choose w b _ using fun μ => by haveI := hcs μ; exact exists_hilbertBasis ℂ (V μ)
  let v : (Σ μ, w μ) → E := fun a => (V a.1).subtypeₗᵢ (b a.1 a.2)
  have hon : Orthonormal ℂ v :=
    hT.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun μ => (b μ).orthonormal)
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hv : ∀ a, ⟪v a, x⟫_ℂ = 0 := fun a =>
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self a)) hx
    have hV : ∀ μ, ∀ y ∈ V μ, ⟪y, x⟫_ℂ = 0 := by
      intro μ y hy
      have h := ((b μ).hasSum_repr ⟨y, hy⟩).mapL ((innerSL ℂ x).comp (V μ).subtypeL)
      have h0 : (fun k => ((innerSL ℂ x).comp (V μ).subtypeL) ((b μ).repr ⟨y, hy⟩ k • b μ k)) =
          fun _ => (0 : ℂ) := by
        funext k
        have := hv ⟨μ, k⟩
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Submodule.subtypeL_apply,
          Submodule.coe_smul, inner_smul_right]
        rw [← inner_conj_symm, show ⟪((b μ k : V μ) : E), x⟫_ℂ = 0 from this]
        simp
      rw [h0] at h
      have h1 : ⟪x, y⟫_ℂ = 0 := by simpa using h.unique hasSum_zero
      rw [← inner_conj_symm, h1, map_zero]
    have hx' : x ∈ (⨆ μ, V μ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.iSup_induction (motive := fun u => ⟪u, x⟫_ℂ = 0) V hu
        (fun μ y hy => hV μ y hy) (by simp) (fun y z hy hz => ?_)
      rw [inner_add_left, hy, hz, add_zero]
    have hbot' : (⨆ μ, V μ)ᗮ = ⊥ := hbot
    rw [hbot'] at hx'
    exact hx'
  refine ⟨Σ μ, w μ, HilbertBasis.mkOfOrthogonalEqBot hon hsp, fun a => ⟨a.1, ?_⟩⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact Module.End.mem_eigenspace_iff.mp (b a.1 a.2).2

end Eig

/-! Stage 8: projections, HS sums of products, endpoint chain, finiteness, LHS. -/

lemma hsSq_star {ι : Type*} (b : HilbertBasis ι ℂ H) (Z : H →L[ℂ] H) :
    hsSq b (star Z) = hsSq b Z := by
  rw [ContinuousLinearMap.star_eq_adjoint, ← hsSq_adjoint b b Z]

lemma tauD_eq_hsSq {ι : Type*} (b : HilbertBasis ι ℂ H) {C : H →L[ℂ] H} (hC : 0 ≤ C) :
    tauD b C = hsSq b (CFC.sqrt C) := by
  conv_lhs => rw [eq_star_sqrt hC]
  exact tauD_star_mul b _

lemma hsSq_le_of_norm_le {ι : Type*} (b : HilbertBasis ι ℂ H) (K Z : H →L[ℂ] H)
    (hK : ∀ x, ‖K x‖ ≤ ‖x‖) : hsSq b (K * Z) ≤ hsSq b Z := by
  unfold hsSq
  refine ENNReal.tsum_le_tsum (fun i => ?_)
  have h : ((‖(K * Z) (b i)‖₊ : ℝ≥0∞)) ≤ ((‖Z (b i)‖₊ : ℝ≥0∞)) := by
    rw [ContinuousLinearMap.mul_apply, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm,
      coe_nnnorm]
    exact hK _
  exact pow_le_pow_left₀ zero_le h 2

lemma proj_pythag {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) :
    ‖x‖ ^ 2 = ‖p x‖ ^ 2 + ‖(1 - p) x‖ ^ 2 := by
  have hsa : ∀ u v : H, ⟪p u, v⟫_ℂ = ⟪u, p v⟫_ℂ := fun u v => hp.isSelfAdjoint.isSymmetric u v
  have hid : ∀ u, p (p u) = p u := fun u => by
    have := congrArg (fun T : H →L[ℂ] H => T u) hp.isIdempotentElem.eq
    simpa using this
  have horth : ⟪p x, (1 - p) x⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right,
      hsa x (p x), hid, hsa x x, sub_self]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (p x) ((1 - p) x) horth
  have hx : p x + (1 - p) x = x := by simp
  rw [hx] at h
  rw [sq, sq, sq]; exact h

lemma norm_proj_le {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) : ‖p x‖ ≤ ‖x‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (by linarith [proj_pythag hp x, sq_nonneg ‖(1 - p) x‖])

lemma norm_one_sub_proj_le {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) :
    ‖(1 - p) x‖ ≤ ‖x‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (by linarith [proj_pythag hp x, sq_nonneg ‖p x‖])

lemma hsSq_proj_split {ι : Type*} (b : HilbertBasis ι ℂ H) {p : H →L[ℂ] H}
    (hp : IsStarProjection p) (Z : H →L[ℂ] H) :
    hsSq b Z = hsSq b (p * Z) + hsSq b ((1 - p) * Z) := by
  unfold hsSq
  rw [← ENNReal.tsum_add]
  refine tsum_congr (fun i => ?_)
  rw [← ofReal_sq_norm, ← ofReal_sq_norm, ← ofReal_sq_norm,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  exact proj_pythag hp (Z (b i))

lemma hsSq_conj {ι : Type*} (b : HilbertBasis ι ℂ H) {C x : H →L[ℂ] H} (hC : 0 ≤ C)
    (hx : IsSelfAdjoint x) : hsSq b (x * CFC.sqrt C) = tauD b (x * C * x) := by
  have hW : IsSelfAdjoint (CFC.sqrt C) := (CFC.sqrt_nonneg C).isSelfAdjoint
  rw [← hsSq_star, star_mul, hW.star_eq, hx.star_eq, ← tauD_star_mul, star_mul, hW.star_eq,
    hx.star_eq]
  conv_rhs => rw [← CFC.sqrt_mul_sqrt_self C hC]
  simp only [mul_assoc]


lemma tauD_sandwich_ne_top {ι : Type*} (b : HilbertBasis ι ℂ H) {X Y : H →L[ℂ] H} (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hXf : tauD b X ≠ ⊤) (hYf : tauD b Y ≠ ⊤) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (hpq : p + q = 1) : tauD b (Y ^ (q / 2) * X ^ p * Y ^ (q / 2)) ≠ ⊤ := by
  have hC : 0 ≤ X + Y := add_nonneg hX hY
  have hCf : tauD b (X + Y) ≠ ⊤ := by
    rw [tauD_add b hX hY]; exact ENNReal.add_ne_top.mpr ⟨hXf, hYf⟩
  have hy : IsSelfAdjoint (Y ^ (q / 2)) := CFC.rpow_nonneg.isSelfAdjoint
  rcases hp.eq_or_lt with h0 | hp'
  · subst h0
    have hq1 : q = 1 := by linarith
    subst hq1
    rw [CFC.rpow_zero X hX, mul_one, ← rpow_half_sq one_pos, CFC.rpow_one Y hY]
    exact hYf
  · have hXC : X ^ p ≤ (X + Y) ^ p :=
      CFC.rpow_le_rpow ⟨hp, by linarith⟩ (le_add_of_nonneg_right hY)
    have hYC : Y ^ q ≤ (X + Y) ^ q :=
      CFC.rpow_le_rpow ⟨hq.le, by linarith⟩ (le_add_of_nonneg_left hX)
    have hc : IsSelfAdjoint ((X + Y) ^ (p / 2)) := CFC.rpow_nonneg.isSelfAdjoint
    refine ne_top_of_le_ne_top hCf ?_
    calc tauD b (Y ^ (q / 2) * X ^ p * Y ^ (q / 2))
        ≤ tauD b (Y ^ (q / 2) * (X + Y) ^ p * Y ^ (q / 2)) := tauD_mono b (conj_le' hy hXC)
      _ = tauD b (Y ^ (q / 2) * ((X + Y) ^ (p / 2) * (X + Y) ^ (p / 2)) * Y ^ (q / 2)) := by
          rw [← rpow_half_sq hp']
      _ = tauD b ((X + Y) ^ (p / 2) * (Y ^ (q / 2) * Y ^ (q / 2)) * (X + Y) ^ (p / 2)) :=
          tauD_conj_swap b hy hc
      _ = tauD b ((X + Y) ^ (p / 2) * Y ^ q * (X + Y) ^ (p / 2)) := by rw [← rpow_half_sq hq]
      _ ≤ tauD b ((X + Y) ^ (p / 2) * (X + Y) ^ q * (X + Y) ^ (p / 2)) :=
          tauD_mono b (conj_le' hc hYC)
      _ = tauD b (X + Y) := by rw [← rpow_sandwich hC hp' hq hpq]

lemma rpow_add_nonneg {a : H →L[ℂ] H} (ha : 0 ≤ a) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    a ^ (x + y) = a ^ x * a ^ y := by
  rcases hy.eq_or_lt with h | h
  · subst h; rw [add_zero, CFC.rpow_zero a ha, mul_one]
  · exact rpow_add_pos hx h

lemma rpow_mul_self_nonneg {a : H →L[ℂ] H} (ha : 0 ≤ a) {y : ℝ} (hy : 0 ≤ y) :
    a ^ y * a ^ y = a ^ (2 * y) := by
  rcases hy.eq_or_lt with h | h
  · subst h; rw [CFC.rpow_zero a ha, mul_one, mul_zero, CFC.rpow_zero a ha]
  · rw [rpow_half_sq (a := a) (show (0:ℝ) < 2 * y by linarith), show 2 * y / 2 = y by ring]

lemma hsSq_rpow_half {ι : Type*} (b : HilbertBasis ι ℂ H) {C : H →L[ℂ] H} (hC : 0 ≤ C) :
    hsSq b (C ^ ((1:ℝ) / 2)) = tauD b C := by
  rw [← tauD_star_mul, (CFC.rpow_nonneg : 0 ≤ C ^ ((1:ℝ) / 2)).isSelfAdjoint.star_eq,
    ← rpow_half_sq one_pos, CFC.rpow_one C hC]

lemma exists_hs_factor {ι : Type*} (b : HilbertBasis ι ℂ H) {A B : H →L[ℂ] H} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hAf : tauD b A ≠ ⊤) (hBf : tauD b B ≠ ⊤) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : s + t = 1) : ∃ U V : H →L[ℂ] H, U * V = A ^ s * B ^ t ∧
      hsSq b (ContinuousLinearMap.adjoint U) ≠ ⊤ ∧ hsSq b V ≠ ⊤ := by
  by_cases h2 : (1:ℝ) / 2 ≤ s
  · refine ⟨A ^ ((1:ℝ) / 2), A ^ (s - 1 / 2) * B ^ t, ?_, ?_, ?_⟩
    · rw [← mul_assoc, ← rpow_add_nonneg hA (x := (1:ℝ) / 2) (y := s - 1 / 2) (by norm_num)
        (by linarith), show (1:ℝ) / 2 + (s - 1 / 2) = s by ring]
    · rw [← ContinuousLinearMap.star_eq_adjoint, hsSq_star, hsSq_rpow_half b hA]; exact hAf
    · rw [← tauD_star_mul, star_mul, (CFC.rpow_nonneg : 0 ≤ B ^ t).isSelfAdjoint.star_eq,
        (CFC.rpow_nonneg : 0 ≤ A ^ (s - 1 / 2)).isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc (A ^ (s - 1 / 2)), rpow_mul_self_nonneg hA (y := s - 1 / 2) (by linarith),
        ← mul_assoc]
      have := tauD_sandwich_ne_top b hA hB hAf hBf (p := 2 * (s - 1 / 2)) (q := 2 * t)
        (by linarith) (by linarith) (by linarith)
      rwa [show 2 * t / 2 = t by ring] at this
  · replace h2 : s < 1 / 2 := lt_of_not_ge h2
    refine ⟨A ^ s * B ^ (t - 1 / 2), B ^ ((1:ℝ) / 2), ?_, ?_, ?_⟩
    · rw [mul_assoc, ← rpow_add_pos (x := t - 1 / 2) (y := (1:ℝ) / 2) (by linarith) (by norm_num),
        show t - 1 / 2 + (1:ℝ) / 2 = t by ring]
    · rw [← ContinuousLinearMap.star_eq_adjoint, ← tauD_star_mul, star_star, star_mul,
        (CFC.rpow_nonneg : 0 ≤ B ^ (t - 1 / 2)).isSelfAdjoint.star_eq,
        (CFC.rpow_nonneg : 0 ≤ A ^ s).isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc (B ^ (t - 1 / 2)), rpow_mul_self_nonneg hB (y := t - 1 / 2) (by linarith),
        ← mul_assoc]
      have := tauD_sandwich_ne_top b hB hA hBf hAf (p := 2 * (t - 1 / 2)) (q := 2 * s)
        (by linarith) (by linarith) (by linarith)
      rwa [show 2 * s / 2 = s by ring] at this
    · rw [hsSq_rpow_half b hB]; exact hBf

end QCT

namespace L46

open QCT
open QAlgorithms.Papers.Independent.Next46.P02
open scoped ENNReal NNReal InnerProductSpace ComplexOrder ComplexConjugate

universe uH

variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma hsSq_mul_le {ι : Type*} (b : HilbertBasis ι ℂ H) (K Z : H →L[ℂ] H) :
    hsSq b (K * Z) ≤ ENNReal.ofReal (‖K‖ ^ 2) * hsSq b Z := by
  unfold hsSq
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun i => ?_)
  rw [ContinuousLinearMap.mul_apply]
  have h := K.le_opNorm (Z (b i))
  have h2 : (‖K (Z (b i))‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal ‖K‖ * (‖Z (b i)‖₊ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by simpa using h)
  calc (‖K (Z (b i))‖₊ : ℝ≥0∞) ^ 2 ≤ (ENNReal.ofReal ‖K‖ * (‖Z (b i)‖₊ : ℝ≥0∞)) ^ 2 :=
        pow_le_pow_left₀ (zero_le) h2 2
    _ = ENNReal.ofReal (‖K‖ ^ 2) * (‖Z (b i)‖₊ : ℝ≥0∞) ^ 2 := by
        rw [mul_pow, ENNReal.ofReal_pow (norm_nonneg _)]

lemma hsSq_ne_top_mul {ι : Type*} (b : HilbertBasis ι ℂ H) (K Z : H →L[ℂ] H)
    (hZ : hsSq b Z ≠ ⊤) : hsSq b (K * Z) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ) (hsSq_mul_le b K Z)

lemma trace_basis_change {ι κ : Type*} (e : HilbertBasis ι ℂ H) (f : HilbertBasis κ ℂ H)
    (U V : H →L[ℂ] H) (hU : hsSq e (ContinuousLinearMap.adjoint U) ≠ ⊤) (hV : hsSq e V ≠ ⊤) :
    HasSum (fun i => ⟪e i, (U * V) (e i)⟫_ℂ) (∑' k, ⟪f k, (U * V) (f k)⟫_ℂ) := by
  have h1 := (trace_swap e f U V hU hV).1
  have hU' : hsSq f (ContinuousLinearMap.adjoint U) ≠ ⊤ := by rwa [← hsSq_basis e f]
  have hV' : hsSq f V ≠ ⊤ := by rwa [← hsSq_basis e f]
  have h2 := (trace_swap f f U V hU' hV').1
  rw [h2.tsum_eq]
  exact h1

lemma diag_real {ι : Type*} (b : HilbertBasis ι ℂ H) {X : H →L[ℂ] H} (hX : IsSelfAdjoint X)
    (i : ι) : ⟪b i, X (b i)⟫_ℂ = ((RCLike.re ⟪b i, X (b i)⟫_ℂ : ℝ) : ℂ) := by
  have h : conj ⟪b i, X (b i)⟫_ℂ = ⟪b i, X (b i)⟫_ℂ := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hX.star_eq]
  exact (Complex.conj_eq_iff_re.mp h).symm

lemma summable_diag {ι : Type*} (b : HilbertBasis ι ℂ H) {X : H →L[ℂ] H} (hX : 0 ≤ X)
    (h : tauD b X ≠ ⊤) : Summable (fun i => RCLike.re ⟪b i, X (b i)⟫_ℂ) := by
  have h0 : ∀ i, 0 ≤ RCLike.re ⟪b i, X (b i)⟫_ℂ := fun i => re_inner_nonneg hX _
  unfold tauD at h
  have := ENNReal.summable_toReal h
  refine this.congr (fun i => ?_)
  exact ENNReal.toReal_ofReal (h0 i)

lemma tauD_toReal {ι : Type*} (b : HilbertBasis ι ℂ H) {X : H →L[ℂ] H} (hX : 0 ≤ X)
    (h : tauD b X ≠ ⊤) : (tauD b X).toReal = ∑' i, RCLike.re ⟪b i, X (b i)⟫_ℂ := by
  have h0 : ∀ i, 0 ≤ RCLike.re ⟪b i, X (b i)⟫_ℂ := fun i => re_inner_nonneg hX _
  unfold tauD
  rw [ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top)]
  exact tsum_congr (fun i => ENNReal.toReal_ofReal (h0 i))

lemma hasSum_diag_nonneg {ι : Type*} (b : HilbertBasis ι ℂ H) {X : H →L[ℂ] H} (hX : 0 ≤ X)
    (h : tauD b X ≠ ⊤) :
    HasSum (fun i => ⟪b i, X (b i)⟫_ℂ) (((∑' i, RCLike.re ⟪b i, X (b i)⟫_ℂ : ℝ)) : ℂ) := by
  have hs := (summable_diag b hX h).hasSum
  have := (Complex.hasSum_ofReal.mpr hs)
  refine this.congr_fun ?_
  intro i
  exact diag_real b (IsSelfAdjoint.of_nonneg hX) i

lemma inner_sa {X : H →L[ℂ] H} (hX : IsSelfAdjoint X) (x y : H) : ⟪x, X y⟫_ℂ = ⟪X x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hX.star_eq]

lemma exists_proj_posPart (D : H →L[ℂ] H) :
    ∃ P : H →L[ℂ] H, IsStarProjection P ∧ P * D⁺ = D⁺ ∧ P * D⁻ = 0 := by
  set K : Submodule ℂ H := (LinearMap.range ((D⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure
    with hK
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨K.starProjection, isStarProjection_starProjection, ?_, ?_⟩
  · ext x
    simp only [ContinuousLinearMap.mul_apply]
    exact Submodule.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x))
  · ext x
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply]
    apply (Submodule.starProjection_apply_eq_zero_iff K).mpr
    have hsa : IsSelfAdjoint (D⁺ : H →L[ℂ] H) := (CFC.posPart_nonneg D).isSelfAdjoint
    have hle : K ≤ (ℂ ∙ (D⁻ x))ᗮ := by
      apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
      rintro y ⟨z, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      change ⟪D⁻ x, D⁺ z⟫_ℂ = 0
      rw [inner_sa hsa, ← ContinuousLinearMap.mul_apply, CFC.posPart_mul_negPart]
      simp
    rw [Submodule.mem_orthogonal]
    intro w hw
    have := hle hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    rw [inner_eq_zero_symm]
    exact this

lemma tauD_posPart_ne_top {ι : Type*} (b : HilbertBasis ι ℂ H) {A B : H →L[ℂ] H} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hAf : tauD b A ≠ ⊤) : tauD b (A - B)⁺ ≠ ⊤ := by
  obtain ⟨P, hP, hPp, hPn⟩ := exists_proj_posPart (A - B)
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hDsa : IsSelfAdjoint (A - B) := (IsSelfAdjoint.of_nonneg hA).sub (IsSelfAdjoint.of_nonneg hB)
  have hps : star (A - B)⁺ = (A - B)⁺ := (CFC.posPart_nonneg (A - B)).isSelfAdjoint.star_eq
  have hpP : (A - B)⁺ * P = (A - B)⁺ := by
    have := congrArg star hPp; rwa [star_mul, hPs, hps] at this
  have hD : (A - B)⁺ - (A - B)⁻ = A - B := CFC.posPart_sub_negPart (A - B) hDsa
  have hPDP : P * (A - B) * P = (A - B)⁺ := by
    calc P * (A - B) * P = P * ((A - B)⁺ - (A - B)⁻) * P := by rw [hD]
      _ = (A - B)⁺ := by rw [mul_sub, sub_mul, hPp, hPn, hpP, zero_mul, sub_zero]
  have hle : (A - B)⁺ ≤ P * A * P := by
    rw [← hPDP, mul_sub, sub_mul]
    exact sub_le_self _ (conj_nonneg' hP.isSelfAdjoint hB)
  have h1 : tauD b (P * A * P) ≠ ⊤ := by
    rw [← hsSq_conj b hA hP.isSelfAdjoint]
    have := hsSq_le_of_norm_le b P (CFC.sqrt A) (fun x => norm_proj_le hP x)
    rw [← tauD_eq_hsSq b hA] at this
    exact ne_top_of_le_ne_top hAf this
  exact ne_top_of_le_ne_top h1 (tauD_mono b hle)

lemma tauD_negPart_ne_top {ι : Type*} (b : HilbertBasis ι ℂ H) {A B : H →L[ℂ] H} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hBf : tauD b B ≠ ⊤) : tauD b (A - B)⁻ ≠ ⊤ := by
  have h : (A - B)⁻ = (B - A)⁺ := by
    rw [show A - B = -(B - A) by abel, CFC.negPart_neg]
  rw [h]
  exact tauD_posPart_ne_top b hB hA hBf

/-! ## Eigenbasis of a positive trace-class operator -/

lemma eigen_basis_of_tauD {ι : Type*} (e : HilbertBasis ι ℂ H) {M : H →L[ℂ] H} (hM : 0 ≤ M)
    (hMf : tauD e M ≠ ⊤) :
    ∃ (κ : Type uH) (f : HilbertBasis κ ℂ H) (m : κ → ℝ),
      (∀ k, M (f k) = ((m k : ℝ) : ℂ) • f k) ∧ (∀ k, 0 ≤ m k) := by
  have hsM : hsSq e (CFC.sqrt M) ≠ ⊤ := by rwa [← tauD_eq_hsSq e hM]
  have hc : IsCompactOperator M := by
    have h1 := (isCompactOperator_of_hs e _ hsM).clm_comp (star (CFC.sqrt M))
    rw [eq_star_sqrt hM]
    exact h1
  obtain ⟨κ, f, hf⟩ := exists_eigen_hilbertBasis (IsSelfAdjoint.of_nonneg hM) hc
  choose μ hμ using hf
  have hμ' : ∀ k, μ k = ⟪f k, M (f k)⟫_ℂ := by
    intro k
    rw [hμ k, inner_smul_right, inner_self_eq_norm_sq_to_K, f.orthonormal.1 k]
    simp
  refine ⟨κ, f, fun k => RCLike.re ⟪f k, M (f k)⟫_ℂ, fun k => ?_, fun k => re_inner_nonneg hM _⟩
  rw [hμ k, hμ' k, ← diag_real f (IsSelfAdjoint.of_nonneg hM) k]

/-! ## The regularized inverse -/

lemma isUnit_add_eps {M : H →L[ℂ] H} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (M + (ε : ℂ) • (1 : H →L[ℂ] H)) := by
  have h1 : ((ε : ℂ) • (1 : H →L[ℂ] H)) = algebraMap ℝ (H →L[ℂ] H) ε := by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have hsp : IsStrictlyPositive (algebraMap ℝ (H →L[ℂ] H) ε) := isStrictlyPositive_algebraMap hε
  rw [h1]
  exact (IsStrictlyPositive.nonneg_add hM hsp).isUnit

lemma inverse_eigen {M : H →L[ℂ] H} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) {x : H} {m : ℝ}
    (hm : 0 ≤ m) (hx : M x = ((m : ℝ) : ℂ) • x) :
    Ring.inverse (M + (ε : ℂ) • (1 : H →L[ℂ] H)) x = (((m + ε)⁻¹ : ℝ) : ℂ) • x ∧
    star (Ring.inverse (M + (ε : ℂ) • (1 : H →L[ℂ] H))) x = (((m + ε)⁻¹ : ℝ) : ℂ) • x := by
  have hU := isUnit_add_eps hM hε
  set X := M + (ε : ℂ) • (1 : H →L[ℂ] H) with hX
  set R := Ring.inverse X with hR
  have hXx : X x = (((m + ε : ℝ)) : ℂ) • x := by
    rw [hX, ContinuousLinearMap.add_apply, hx, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, ← add_smul]
    push_cast; ring_nf
  have hne : ((m + ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : m + ε ≠ 0)
  have hXs : star X = X := by
    rw [hX, star_add, (IsSelfAdjoint.of_nonneg hM).star_eq, star_smul, star_one]
    simp [Complex.conj_ofReal]
  have h1 : R * X = 1 := Ring.inverse_mul_cancel X hU
  have h2 : star R * X = 1 := by
    have := congrArg star (Ring.mul_inverse_cancel X hU)
    rwa [star_mul, star_one, hXs] at this
  have key : ∀ T : H →L[ℂ] H, T * X = 1 → T x = (((m + ε)⁻¹ : ℝ) : ℂ) • x := by
    intro T hT
    have h3 : T (X x) = x := by rw [← ContinuousLinearMap.mul_apply, hT]; rfl
    rw [hXx, map_smul] at h3
    have h4 : T x = (((m + ε)⁻¹ : ℝ) : ℂ) • ((((m + ε : ℝ)) : ℂ) • T x) := by
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith : m + ε ≠ 0)]
      simp
    rw [h4, h3]
  exact ⟨key R h1, key (star R) h2⟩

/-! ## The diagonal terms and the vanishing cross trace -/

lemma inner_real {X : H →L[ℂ] H} (hX : IsSelfAdjoint X) (x : H) :
    ⟪x, X x⟫_ℂ = ((RCLike.re ⟪x, X x⟫_ℂ : ℝ) : ℂ) := by
  have h : conj ⟪x, X x⟫_ℂ = ⟪x, X x⟫_ℂ := by
    rw [inner_conj_symm, inner_sa hX]
  exact (Complex.conj_eq_iff_re.mp h).symm

lemma term_eq {A B M Hp Hn R : H →L[ℂ] H} (hA : A = M - Hn) (hB : B = M - Hp)
    (hMsa : IsSelfAdjoint M) (hHnsa : IsSelfAdjoint Hn) (hHpsa : IsSelfAdjoint Hp)
    {x : H} (hx1 : ‖x‖ = 1) {m ε : ℝ} (hMx : M x = ((m : ℝ) : ℂ) • x)
    (hRx : R x = (((m + ε)⁻¹ : ℝ) : ℂ) • x) (hRsx : star R x = (((m + ε)⁻¹ : ℝ) : ℂ) • x) :
    ⟪x, (A * R * B) x⟫_ℂ =
      ((m ^ 2 / (m + ε) - m / (m + ε) * (RCLike.re ⟪x, Hp x⟫_ℂ + RCLike.re ⟪x, Hn x⟫_ℂ) : ℝ) : ℂ)
        + ⟪x, (Hn * R * Hp) x⟫_ℂ := by
  have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx1]; simp
  have hMR : ∀ y, ⟪x, M (R y)⟫_ℂ = ((m * (m + ε)⁻¹ : ℝ) : ℂ) * ⟪x, y⟫_ℂ := by
    intro y
    rw [inner_sa hMsa, hMx, inner_smul_left, Complex.conj_ofReal,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hRsx,
      inner_smul_left, Complex.conj_ofReal]
    push_cast; ring
  have hp := inner_real hHpsa x
  have hn := inner_real hHnsa x
  rw [hA, hB]
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, map_sub, hMx, map_smul,
    hRx, inner_sub_right, inner_smul_right, hxx]
  rw [hMR, hp, hn]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  push_cast
  field_simp
  ring

lemma cross_trace_zero {κ : Type*} (f : HilbertBasis κ ℂ H) {Hp Hn : H →L[ℂ] H} (R : H →L[ℂ] H)
    (hHp0 : 0 ≤ Hp) (hHn0 : 0 ≤ Hn) (hnp : Hn * Hp = 0) (hHnf : tauD f Hn ≠ ⊤) :
    HasSum (fun k => ⟪f k, (Hn * R * Hp) (f k)⟫_ℂ) 0 := by
  set S := CFC.sqrt Hn with hSdef
  have hSS : S * S = Hn := CFC.sqrt_mul_sqrt_self Hn hHn0
  have hSs : star S = S := (CFC.sqrt_nonneg Hn).isSelfAdjoint.star_eq
  have hHps : star Hp = Hp := (IsSelfAdjoint.of_nonneg hHp0).star_eq
  have hSHp : S * Hp = 0 := by
    ext x
    have h1 := re_inner_eq_sqrt hHn0 (Hp x)
    have h2 : Hn (Hp x) = 0 := by rw [← ContinuousLinearMap.mul_apply, hnp]; rfl
    rw [h2, inner_zero_right, map_zero] at h1
    have : ‖S (Hp x)‖ = 0 := by nlinarith [norm_nonneg (S (Hp x))]
    simpa [ContinuousLinearMap.mul_apply] using norm_eq_zero.mp this
  have hHpS : Hp * S = 0 := by
    have := congrArg star hSHp
    rwa [star_mul, hSs, hHps, star_zero] at this
  have hS : hsSq f S ≠ ⊤ := by rw [hSdef, ← tauD_eq_hsSq f hHn0]; exact hHnf
  have hU : hsSq f (ContinuousLinearMap.adjoint S) ≠ ⊤ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hSs]; exact hS
  have hV : hsSq f (S * R * Hp) ≠ ⊤ := by
    rw [← hsSq_star, star_mul, star_mul, hSs, ← mul_assoc]
    exact hsSq_ne_top_mul f _ S hS
  have h := (trace_swap f f S (S * R * Hp) hU hV).1
  have e1 : S * (S * R * Hp) = Hn * R * Hp := by rw [← mul_assoc, ← mul_assoc, hSS]
  have e2 : S * R * Hp * S = 0 := by rw [mul_assoc, hHpS, mul_zero]
  rw [e1, e2] at h
  simpa using h

/-! ## Main statement -/

open Filter Topology in
theorem main46 (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hAtr : IsModulusTraceClass A)
    (hB : 0 ≤ B) (hBtr : IsModulusTraceClass B) :
    Tendsto (fun ε : ℝ =>
        basisOperatorTrace (A * Ring.inverse (MultiQHT.opMax A B + (ε : ℂ) • 1) * B))
      (𝓝[>] 0) (𝓝 (basisOperatorTrace (MultiQHT.opMin A B))) := by
  have hDsa : IsSelfAdjoint (A - B) :=
    (IsSelfAdjoint.of_nonneg hA).sub (IsSelfAdjoint.of_nonneg hB)
  have hHp0 : 0 ≤ (A - B)⁺ := CFC.posPart_nonneg _
  have hHn0 : 0 ≤ (A - B)⁻ := CFC.negPart_nonneg _
  have hpn : (A - B)⁺ * (A - B)⁻ = 0 := CFC.posPart_mul_negPart _
  have hnp : (A - B)⁻ * (A - B)⁺ = 0 := by
    have := congrArg star hpn
    rwa [star_mul, (IsSelfAdjoint.of_nonneg hHp0).star_eq, (IsSelfAdjoint.of_nonneg hHn0).star_eq,
      star_zero] at this
  have hD : (A - B)⁺ - (A - B)⁻ = A - B := CFC.posPart_sub_negPart _ hDsa
  have habs : CFC.abs (A - B) = (A - B)⁺ + (A - B)⁻ := (CFC.posPart_add_negPart _ hDsa).symm
  set Hp := (A - B)⁺ with hHpdef
  set Hn := (A - B)⁻ with hHndef
  have hHn' : Hn = Hp - (A - B) := by rw [← hD]; abel
  have hMB : MultiQHT.opMax A B = B + Hp := by
    unfold MultiQHT.opMax
    rw [habs, hHn']
    have h2 : A + B + (Hp + (Hp - (A - B))) = (2 : ℂ) • (B + Hp) := by rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  have hmin : MultiQHT.opMin A B = (B + Hp) - Hp - Hn := by
    unfold MultiQHT.opMin
    rw [habs, hHn']
    have h2 : A + B - (Hp + (Hp - (A - B))) = (2 : ℂ) • (B + Hp - Hp - (Hp - (A - B))) := by
      rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  set M := MultiQHT.opMax A B with hMdef
  rw [← hMB] at hmin
  have hA' : A = M - Hn := by rw [hMB, hHn']; abel
  have hB' : B = M - Hp := by rw [hMB]; abel
  have hM0 : 0 ≤ M := by rw [hMB]; exact add_nonneg hB hHp0
  have hMsa : IsSelfAdjoint M := IsSelfAdjoint.of_nonneg hM0
  -- the reference basis
  obtain ⟨e, he⟩ : ∃ e : HilbertBasis (basisIndex ℂ H) ℂ H, e = referenceBasis := ⟨_, rfl⟩
  have htr : ∀ T : H →L[ℂ] H, basisOperatorTrace T = ∑' i, ⟪e i, T (e i)⟫_ℂ := by
    intro T; rw [he]; rfl
  have hAf : tauD e A ≠ ⊤ := by rw [he]; exact tauD_ref_ne_top hA hAtr
  have hBf : tauD e B ≠ ⊤ := by rw [he]; exact tauD_ref_ne_top hB hBtr
  have hHpf : tauD e Hp ≠ ⊤ := tauD_posPart_ne_top e hA hB hAf
  have hHnf : tauD e Hn ≠ ⊤ := tauD_negPart_ne_top e hA hB hBf
  have hMf : tauD e M ≠ ⊤ := by
    rw [hMB, tauD_add e hB hHp0]; exact ENNReal.add_ne_top.mpr ⟨hBf, hHpf⟩
  obtain ⟨κ, f, m, hmf, hm0⟩ := eigen_basis_of_tauD e hM0 hMf
  have hMf' : tauD f M ≠ ⊤ := by rwa [← tauD_basis e f hM0]
  have hHpf' : tauD f Hp ≠ ⊤ := by rwa [← tauD_basis e f hHp0]
  have hHnf' : tauD f Hn ≠ ⊤ := by rwa [← tauD_basis e f hHn0]
  set hp : κ → ℝ := fun k => RCLike.re ⟪f k, Hp (f k)⟫_ℂ with hhpdef
  set hn : κ → ℝ := fun k => RCLike.re ⟪f k, Hn (f k)⟫_ℂ with hhndef
  have hmdiag : ∀ k, RCLike.re ⟪f k, M (f k)⟫_ℂ = m k := by
    intro k
    rw [hmf k, inner_smul_right, inner_self_eq_norm_sq_to_K, f.orthonormal.1 k]
    simp
  have hSm : Summable m := (summable_diag f hM0 hMf').congr hmdiag
  have hShp : Summable hp := summable_diag f hHp0 hHpf'
  have hShn : Summable hn := summable_diag f hHn0 hHnf'
  have hp0 : ∀ k, 0 ≤ hp k := fun k => re_inner_nonneg hHp0 _
  have hn0 : ∀ k, 0 ≤ hn k := fun k => re_inner_nonneg hHn0 _
  have hHpM : Hp ≤ M := by rw [← sub_nonneg, ← hB']; exact hB
  have hHnM : Hn ≤ M := by rw [← sub_nonneg, ← hA']; exact hA
  have hpm : ∀ k, hp k ≤ m k := by
    intro k; rw [← hmdiag k]; exact re_inner_mono hHpM _
  have hnm : ∀ k, hn k ≤ m k := by
    intro k; rw [← hmdiag k]; exact re_inner_mono hHnM _
  -- the regularized diagonal sums
  set g : ℝ → κ → ℝ := fun ε k => m k ^ 2 / (m k + ε) - m k / (m k + ε) * (hp k + hn k)
    with hgdef
  have hg_bound : ∀ ε : ℝ, 0 < ε → ∀ k, ‖g ε k‖ ≤ m k + hp k + hn k := by
    intro ε hε k
    have hmε : 0 < m k + ε := by linarith [hm0 k]
    have h1 : 0 ≤ m k ^ 2 / (m k + ε) := by positivity
    have h2 : m k ^ 2 / (m k + ε) ≤ m k := by
      rw [div_le_iff₀ hmε]; nlinarith [hm0 k]
    have h3 : 0 ≤ m k / (m k + ε) := by positivity [hm0 k]
    have h4 : m k / (m k + ε) ≤ 1 := by rw [div_le_one hmε]; linarith
    have h5 : 0 ≤ hp k + hn k := by linarith [hp0 k, hn0 k]
    have h6 : m k / (m k + ε) * (hp k + hn k) ≤ hp k + hn k := by nlinarith
    have h7 : 0 ≤ m k / (m k + ε) * (hp k + hn k) := mul_nonneg h3 h5
    rw [Real.norm_eq_abs, abs_le]
    simp only [hgdef]
    constructor <;> linarith
  have hSb : Summable (fun k => m k + hp k + hn k) := (hSm.add hShp).add hShn
  have hg_sum : ∀ ε : ℝ, 0 < ε → Summable (g ε) := fun ε hε =>
    Summable.of_norm_bounded hSb (hg_bound ε hε)
  -- the trace identity for `ε > 0`
  have htrace : ∀ ε : ℝ, 0 < ε →
      basisOperatorTrace (A * Ring.inverse (M + (ε : ℂ) • 1) * B) = ((∑' k, g ε k : ℝ) : ℂ) := by
    intro ε hε
    set R := Ring.inverse (M + (ε : ℂ) • (1 : H →L[ℂ] H)) with hRdef
    have hRf := fun k => inverse_eigen hM0 hε (hm0 k) (hmf k)
    have hterm : ∀ k, ⟪f k, (A * R * B) (f k)⟫_ℂ =
        ((g ε k : ℝ) : ℂ) + ⟪f k, (Hn * R * Hp) (f k)⟫_ℂ := by
      intro k
      exact term_eq hA' hB' hMsa (IsSelfAdjoint.of_nonneg hHn0) (IsSelfAdjoint.of_nonneg hHp0)
        (f.orthonormal.1 k) (hmf k) (hRf k).1 (hRf k).2
    have hsumf : HasSum (fun k => ⟪f k, (A * R * B) (f k)⟫_ℂ) (((∑' k, g ε k : ℝ) : ℂ) + 0) := by
      have h1 : HasSum (fun k => ((g ε k : ℝ) : ℂ)) ((∑' k, g ε k : ℝ) : ℂ) :=
        Complex.hasSum_ofReal.mpr (hg_sum ε hε).hasSum
      have h2 := cross_trace_zero f R hHp0 hHn0 hnp hHnf'
      exact (h1.add h2).congr_fun (fun k => hterm k)
    have hsqA : hsSq e (CFC.sqrt A) ≠ ⊤ := by rw [← tauD_eq_hsSq e hA]; exact hAf
    have hU : hsSq e (ContinuousLinearMap.adjoint (CFC.sqrt A)) ≠ ⊤ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq]
      exact hsqA
    have hV : hsSq e (CFC.sqrt A * (R * B)) ≠ ⊤ := by
      rw [← hsSq_star, star_mul, (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq]
      exact hsSq_ne_top_mul e _ _ hsqA
    have hfac : CFC.sqrt A * (CFC.sqrt A * (R * B)) = A * R * B := by
      rw [← mul_assoc, CFC.sqrt_mul_sqrt_self A hA, mul_assoc]
    have hbc := trace_basis_change e f (CFC.sqrt A) (CFC.sqrt A * (R * B)) hU hV
    rw [hfac] at hbc
    calc basisOperatorTrace (A * R * B) = ∑' i, ⟪e i, (A * R * B) (e i)⟫_ℂ := htr _
      _ = ∑' k, ⟪f k, (A * R * B) (f k)⟫_ℂ := hbc.tsum_eq
      _ = ((∑' k, g ε k : ℝ) : ℂ) + 0 := hsumf.tsum_eq
      _ = ((∑' k, g ε k : ℝ) : ℂ) := add_zero _
  -- the limit `ε → 0+`
  have hlim : Tendsto (fun ε => ∑' k, g ε k) (𝓝[>] 0) (𝓝 (∑' k, (m k - (hp k + hn k)))) := by
    apply tendsto_tsum_of_dominated_convergence (bound := fun k => m k + hp k + hn k) hSb
    · intro k
      by_cases hmk : m k = 0
      · have hpk : hp k = 0 := le_antisymm (hmk ▸ hpm k) (hp0 k)
        have hnk : hn k = 0 := le_antisymm (hmk ▸ hnm k) (hn0 k)
        have : (fun ε => g ε k) = fun _ => (0 : ℝ) := by
          funext ε; simp [hgdef, hmk, hpk, hnk]
        rw [this, hmk, hpk, hnk]; simpa using tendsto_const_nhds
      · have hmpos : 0 < m k := lt_of_le_of_ne (hm0 k) (Ne.symm hmk)
        have hc : ContinuousAt (fun ε : ℝ => m k ^ 2 / (m k + ε) - m k / (m k + ε) * (hp k + hn k))
            0 := by
          have hne : m k + 0 ≠ 0 := by linarith
          apply ContinuousAt.sub
          · exact continuousAt_const.div (continuousAt_const.add continuousAt_id) hne
          · exact (continuousAt_const.div (continuousAt_const.add continuousAt_id) hne).mul
              continuousAt_const
        have h0 : m k ^ 2 / (m k + 0) - m k / (m k + 0) * (hp k + hn k) = m k - (hp k + hn k) := by
          rw [add_zero, pow_two, mul_self_div_self, div_self hmk, one_mul]
        have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rw [h0] at this
        exact this
    · filter_upwards [self_mem_nhdsWithin] with ε hε k
      exact hg_bound ε hε k
  -- the trace of `A ∧ B`
  have hmintr : basisOperatorTrace (MultiQHT.opMin A B) = ((∑' k, (m k - (hp k + hn k)) : ℝ) : ℂ) := by
    rw [hmin, htr]
    have h1 := hasSum_diag_nonneg e hM0 hMf
    have h2 := hasSum_diag_nonneg e hHp0 hHpf
    have h3 := hasSum_diag_nonneg e hHn0 hHnf
    have h4 := (h1.sub h2).sub h3
    have e4 : (fun i => ⟪e i, (M - Hp - Hn) (e i)⟫_ℂ) =
        fun i => ⟪e i, M (e i)⟫_ℂ - ⟪e i, Hp (e i)⟫_ℂ - ⟪e i, Hn (e i)⟫_ℂ := by
      funext i; simp [inner_sub_right]
    rw [e4, h4.tsum_eq]
    rw [← tauD_toReal e hM0 hMf, ← tauD_toReal e hHp0 hHpf, ← tauD_toReal e hHn0 hHnf,
      tauD_basis e f hM0, tauD_basis e f hHp0, tauD_basis e f hHn0,
      tauD_toReal f hM0 hMf', tauD_toReal f hHp0 hHpf', tauD_toReal f hHn0 hHnf',
      tsum_congr hmdiag]
    rw [hSm.tsum_sub (hShp.add hShn), hShp.tsum_add hShn]
    push_cast; ring
  rw [hmintr]
  refine Tendsto.congr' ?_ ((Complex.continuous_ofReal.tendsto _).comp hlim)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (htrace ε hε).symm

end L46


namespace T42

open QCT L46
open QAlgorithms.Papers.Independent.Next46.P02 MultiQHT
open scoped ENNReal NNReal InnerProductSpace ComplexOrder ComplexConjugate

universe uH

variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Eigen-expansion of a quadratic form. -/
lemma quad_eigen {ι : Type*} {A : H →L[ℂ] H} (u : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (hu : IsEigenbasis A u a) (x : H) :
    HasSum (fun i => a i * ‖⟪u i, x⟫_ℂ‖ ^ 2) (RCLike.re ⟪x, A x⟫_ℂ) := by
  have h1 : HasSum (fun i => ⟪u i, x⟫_ℂ • u i) x := by
    simpa [u.repr_apply_apply] using u.hasSum_repr x
  have h2 : HasSum (fun i => ⟪u i, x⟫_ℂ • A (u i)) (A x) := by
    simpa using h1.mapL A
  have h3 : HasSum (fun i => ⟪x, ⟪u i, x⟫_ℂ • A (u i)⟫_ℂ) ⟪x, A x⟫_ℂ := by
    simpa using h2.mapL (innerSL ℂ x)
  have h4 := Complex.hasSum_re h3
  refine h4.congr_fun (fun i => ?_)
  rw [hu i, inner_smul_right, inner_smul_right, ← inner_conj_symm x (u i)]
  rw [show (⟪u i, x⟫_ℂ * ((a i : ℂ) * (starRingEnd ℂ) ⟪u i, x⟫_ℂ)) =
      ((a i : ℂ) * (⟪u i, x⟫_ℂ * (starRingEnd ℂ) ⟪u i, x⟫_ℂ)) by ring, Complex.mul_conj]
  rw [Complex.normSq_eq_norm_sq]
  norm_cast

lemma parseval_hasSum {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  simpa [b.repr_apply_apply, LinearIsometryEquiv.norm_map] using h

lemma hmean_nonneg' (s x y : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ hmean s x y := by
  unfold hmean
  split_ifs
  · exact le_refl 0
  · apply div_nonneg (mul_nonneg hx hy)
    nlinarith

lemma hmean_le_left (s x y : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    hmean s x y ≤ x / (1 - s) := by
  unfold hmean
  have h1s : 0 < 1 - s := by linarith
  split_ifs with h
  · positivity
  · have hy' : 0 < y := lt_of_le_of_ne hy (fun h' => h (by rw [← h']; ring))
    have hx' : 0 < x := lt_of_le_of_ne hx (fun h' => h (by rw [← h']; ring))
    rw [div_le_div_iff₀ (by nlinarith) h1s]
    nlinarith [mul_pos hx' hy', mul_pos (mul_pos hx' hx') hs0]

/-- The pointwise form of the supremum representation. -/
lemma hmean_ge_quad (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c z : ℂ) :
    2 * (a * b * (z * conj c).re) - (1 - s) * (a * b ^ 2 * ‖z‖ ^ 2) - s * (a ^ 2 * b * ‖z‖ ^ 2) ≤
      hmean s (a * ‖c‖ ^ 2) (b * ‖c‖ ^ 2) := by
  have h1s : 0 < 1 - s := by linarith
  set D := s * a + (1 - s) * b with hD
  have hkey : 2 * (z * conj c).re ≤ ‖c‖ ^ 2 / D + D * ‖z‖ ^ 2 ∨ D = 0 := by
    by_cases hD0 : D = 0
    · exact Or.inr hD0
    · left
      have hDpos : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hD0)
      have hsq : 0 ≤ ‖c - (D : ℂ) * z‖ ^ 2 := sq_nonneg _
      have hexp : ‖c - (D : ℂ) * z‖ ^ 2 = ‖c‖ ^ 2 - 2 * D * (z * conj c).re + D ^ 2 * ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul,
          Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        have : (c * (starRingEnd ℂ) ((D : ℂ) * z)).re = D * (z * conj c).re := by
          rw [map_mul, Complex.conj_ofReal]
          rw [show c * ((D : ℂ) * (starRingEnd ℂ) z) = (D : ℂ) * (c * (starRingEnd ℂ) z) by ring,
            Complex.re_ofReal_mul]
          congr 1
          rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
        rw [this]; ring
      rw [hexp] at hsq
      rw [div_add' _ _ _ hD0, le_div_iff₀ hDpos]
      nlinarith
  unfold hmean
  split_ifs with h
  · -- one of `a`, `b`, `‖c‖` vanishes
    have : a = 0 ∨ b = 0 ∨ ‖c‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (Or.inr h'')
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact Or.inr (Or.inl h'')
        · exact Or.inr (Or.inr h'')
    rcases this with h0 | h0 | h0
    · rw [h0]; simp
    · rw [h0]; simp
    · have hc : c = 0 := by
        have : ‖c‖ = 0 := by nlinarith [norm_nonneg c]
        exact norm_eq_zero.mp this
      rw [hc]; simp
      have : 0 ≤ (1 - s) * (a * b ^ 2 * ‖z‖ ^ 2) + s * (a ^ 2 * b * ‖z‖ ^ 2) := by positivity
      linarith
  · have ha' : 0 < a := lt_of_le_of_ne ha (fun h' => h (by rw [← h']; ring))
    have hb' : 0 < b := lt_of_le_of_ne hb (fun h' => h (by rw [← h']; ring))
    have hDpos : 0 < D := by positivity
    rcases hkey with hk | hk
    · have hc2 : 0 < ‖c‖ ^ 2 := by
        rcases (sq_nonneg ‖c‖).lt_or_eq with h' | h'
        · exact h'
        · exfalso; apply h; rw [← h']; ring
      have e : a * ‖c‖ ^ 2 * (b * ‖c‖ ^ 2) / (s * (a * ‖c‖ ^ 2) + (1 - s) * (b * ‖c‖ ^ 2)) =
          a * b * (‖c‖ ^ 2 / D) := by
        rw [hD]; field_simp
      rw [e]
      have hab : 0 < a * b := mul_pos ha' hb'
      have : 2 * (a * b * (z * conj c).re) ≤ a * b * (‖c‖ ^ 2 / D) + a * b * (D * ‖z‖ ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hk hab.le]
      have e2 : a * b * (D * ‖z‖ ^ 2) = (1 - s) * (a * b ^ 2 * ‖z‖ ^ 2) + s * (a ^ 2 * b * ‖z‖ ^ 2) := by
        rw [hD]; ring
      linarith
    · exact absurd hk hDpos.ne'

/-- The supremum representation of `HM_s` as a lower bound (Nussbaum–Szkoła coordinates). -/
lemma sr_bound {ι κ : Type*} {A B : H →L[ℂ] H}
    (u : HilbertBasis ι ℂ H) (a : ι → ℝ) (hu : IsEigenbasis A u a) (ha0 : ∀ i, 0 ≤ a i)
    (v : HilbertBasis κ ℂ H) (b : κ → ℝ) (hv : IsEigenbasis B v b) (hb0 : ∀ j, 0 ≤ b j)
    (hAs : Summable a) (hBsa : IsSelfAdjoint B)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z)
    {t1 t2 t3 : ℝ}
    (ht1 : HasSum (fun i => a i * RCLike.re ⟪u i, (Z * B) (u i)⟫_ℂ) t1)
    (ht2 : HasSum (fun j => b j ^ 2 * RCLike.re ⟪Z (v j), A (Z (v j))⟫_ℂ) t2)
    (ht3 : HasSum (fun i => a i ^ 2 * RCLike.re ⟪Z (u i), B (Z (u i))⟫_ℂ) t3) :
    2 * t1 - (1 - s) * t2 - s * t3 ≤ classicalHM s (nsP a u v) (nsQ u b v) := by
  have h1s : 0 < 1 - s := by linarith
  set c : ι × κ → ℂ := fun p => ⟪u p.1, v p.2⟫_ℂ with hc
  set z : ι × κ → ℂ := fun p => ⟪u p.1, Z (v p.2)⟫_ℂ with hz
  set G0 : ι × κ → ℝ := fun p => a p.1 * ‖c p‖ ^ 2 with hG0def
  set G1 : ι × κ → ℝ := fun p => a p.1 * b p.2 * (z p * conj (c p)).re with hG1def
  set G2 : ι × κ → ℝ := fun p => a p.1 * b p.2 ^ 2 * ‖z p‖ ^ 2 with hG2def
  set G3 : ι × κ → ℝ := fun p => a p.1 ^ 2 * b p.2 * ‖z p‖ ^ 2 with hG3def
  -- G0
  have hG0fib : ∀ i, HasSum (fun j => G0 (i, j)) (a i) := by
    intro i
    have h := (parseval_hasSum v (u i)).mul_left (a i)
    rw [u.orthonormal.1 i, one_pow, mul_one] at h
    refine h.congr_fun (fun j => ?_)
    simp only [hG0def, hc]; rw [norm_inner_symm]
  have hG0 : Summable G0 :=
    (summable_prod_of_nonneg (fun p => by have := ha0 p.1; positivity)).mpr
      ⟨fun i => (hG0fib i).summable, hAs.congr (fun i => (hG0fib i).tsum_eq.symm)⟩
  -- G2 (fibres over `j`)
  set G2' : κ × ι → ℝ := fun q => G2 (q.2, q.1) with hG2'def
  have hG2fib : ∀ j, HasSum (fun i => G2' (j, i)) (b j ^ 2 * RCLike.re ⟪Z (v j), A (Z (v j))⟫_ℂ) := by
    intro j
    have h := (quad_eigen u a hu (Z (v j))).mul_left (b j ^ 2)
    refine h.congr_fun (fun i => ?_)
    simp only [hG2'def, hG2def, hz]; ring
  have hG2' : Summable G2' :=
    (summable_prod_of_nonneg (fun q => by have := ha0 q.2; simp only [hG2'def, hG2def]; positivity)).mpr
      ⟨fun j => (hG2fib j).summable, ht2.summable.congr (fun j => (hG2fib j).tsum_eq.symm)⟩
  have hG2eq : G2' = G2 ∘ (Equiv.prodComm κ ι) := by funext q; rfl
  have hG2 : Summable G2 := by
    rw [hG2eq] at hG2'; exact (Equiv.prodComm κ ι).summable_iff.mp hG2'
  have hG2sum : ∑' p, G2 p = t2 := by
    rw [← Equiv.tsum_eq (Equiv.prodComm κ ι)]
    show ∑' q, G2' q = t2
    rw [hG2'.tsum_prod' (fun j => (hG2fib j).summable)]
    rw [tsum_congr (fun j => (hG2fib j).tsum_eq)]
    exact ht2.tsum_eq
  -- G3 (fibres over `i`)
  have hG3fib : ∀ i, HasSum (fun j => G3 (i, j)) (a i ^ 2 * RCLike.re ⟪Z (u i), B (Z (u i))⟫_ℂ) := by
    intro i
    have h := (quad_eigen v b hv (Z (u i))).mul_left (a i ^ 2)
    refine h.congr_fun (fun j => ?_)
    simp only [hG3def, hz]
    rw [inner_sa hZ, norm_inner_symm]; ring
  have hG3 : Summable G3 :=
    (summable_prod_of_nonneg (fun p => by have := hb0 p.2; simp only [hG3def]; positivity)).mpr
      ⟨fun i => (hG3fib i).summable, ht3.summable.congr (fun i => (hG3fib i).tsum_eq.symm)⟩
  have hG3sum : ∑' p, G3 p = t3 := by
    rw [hG3.tsum_prod' (fun i => (hG3fib i).summable), tsum_congr (fun i => (hG3fib i).tsum_eq)]
    exact ht3.tsum_eq
  -- G1 (fibres over `i`)
  have hG1fib : ∀ i, HasSum (fun j => G1 (i, j)) (a i * RCLike.re ⟪u i, (Z * B) (u i)⟫_ℂ) := by
    intro i
    have hB1 : HasSum (fun j => ⟪v j, B (u i)⟫_ℂ • v j) (B (u i)) := by
      simpa [v.repr_apply_apply] using v.hasSum_repr (B (u i))
    have hB2 : ∀ j, ⟪v j, B (u i)⟫_ℂ = (b j : ℂ) * conj (c (i, j)) := by
      intro j
      rw [inner_sa hBsa, hv j, inner_smul_left, Complex.conj_ofReal, hc]
      simp only
      rw [inner_conj_symm]
    have hB3 : HasSum (fun j => ⟪u i, Z (((b j : ℂ) * conj (c (i, j))) • v j)⟫_ℂ)
        ⟪u i, Z (B (u i))⟫_ℂ := by
      have := (hB1.mapL Z).mapL (innerSL ℂ (u i))
      simp only [innerSL_apply_apply] at this
      refine this.congr_fun (fun j => ?_)
      rw [hB2 j]
    have hB4 := Complex.hasSum_re hB3
    have hB5 := hB4.mul_left (a i)
    refine hB5.congr_fun (fun j => ?_)
    simp only [hG1def, hz, map_smul, inner_smul_right]
    rw [show (b j : ℂ) * conj (c (i, j)) * ⟪u i, Z (v j)⟫_ℂ =
      (b j : ℂ) * (⟪u i, Z (v j)⟫_ℂ * conj (c (i, j))) by ring, Complex.re_ofReal_mul]
    ring
  have hG1bound : ∀ p, ‖G1 p‖ ≤ (G2 p + G0 p) / 2 := by
    intro p
    have hab : 0 ≤ a p.1 * b p.2 := mul_nonneg (ha0 p.1) (hb0 p.2)
    have h1 : |(z p * conj (c p)).re| ≤ ‖z p‖ * ‖c p‖ := by
      calc |(z p * conj (c p)).re| ≤ ‖z p * conj (c p)‖ := Complex.abs_re_le_norm _
        _ = ‖z p‖ * ‖c p‖ := by rw [norm_mul, Complex.norm_conj]
    rw [Real.norm_eq_abs]
    simp only [hG1def, hG2def, hG0def]
    rw [abs_mul, abs_of_nonneg hab]
    have h2 : b p.2 * (‖z p‖ * ‖c p‖) ≤ (b p.2 ^ 2 * ‖z p‖ ^ 2 + ‖c p‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (b p.2 * ‖z p‖ - ‖c p‖)]
    have h3 := mul_le_mul_of_nonneg_left h1 hab
    have h4 := mul_le_mul_of_nonneg_left h2 (ha0 p.1)
    nlinarith
  have hG1 : Summable G1 := Summable.of_norm_bounded ((hG2.add hG0).div_const 2) hG1bound
  have hG1sum : ∑' p, G1 p = t1 := by
    rw [hG1.tsum_prod' (fun i => (hG1fib i).summable), tsum_congr (fun i => (hG1fib i).tsum_eq)]
    exact ht1.tsum_eq
  -- the harmonic-mean family
  set F : ι × κ → ℝ := fun p => hmean s (nsP a u v p) (nsQ u b v p) with hFdef
  have hnsP : ∀ p, nsP a u v p = a p.1 * ‖c p‖ ^ 2 := fun p => rfl
  have hnsQ : ∀ p, nsQ u b v p = b p.2 * ‖c p‖ ^ 2 := fun p => rfl
  have hF0 : ∀ p, 0 ≤ F p := fun p => by
    simp only [hFdef]; rw [hnsP, hnsQ]
    exact hmean_nonneg' s _ _ hs0 hs1 (by have := ha0 p.1; positivity) (by have := hb0 p.2; positivity)
  have hFle : ∀ p, F p ≤ G0 p / (1 - s) := fun p => by
    simp only [hFdef]; rw [hnsP, hnsQ]
    exact hmean_le_left s _ _ hs0 hs1 (by have := ha0 p.1; positivity) (by have := hb0 p.2; positivity)
  have hF : Summable F := Summable.of_nonneg_of_le hF0 hFle (hG0.div_const _)
  have hpt : ∀ p, 2 * G1 p - (1 - s) * G2 p - s * G3 p ≤ F p := fun p => by
    simp only [hFdef, hG1def, hG2def, hG3def]; rw [hnsP, hnsQ]
    exact hmean_ge_quad s (a p.1) (b p.2) hs0 hs1 (ha0 p.1) (hb0 p.2) (c p) (z p)
  have hL : Summable (fun p => 2 * G1 p - (1 - s) * G2 p - s * G3 p) :=
    ((hG1.mul_left 2).sub (hG2.mul_left (1 - s))).sub (hG3.mul_left s)
  calc 2 * t1 - (1 - s) * t2 - s * t3
      = ∑' p, (2 * G1 p - (1 - s) * G2 p - s * G3 p) := by
        rw [Summable.tsum_sub ((hG1.mul_left 2).sub (hG2.mul_left (1 - s))) (hG3.mul_left s),
          Summable.tsum_sub (hG1.mul_left 2) (hG2.mul_left (1 - s)), tsum_mul_left, tsum_mul_left,
          tsum_mul_left, hG1sum, hG2sum, hG3sum]
    _ ≤ ∑' p, F p := Summable.tsum_le_tsum hpt hL hF
    _ = classicalHM s (nsP a u v) (nsQ u b v) := rfl

/-- `⟪H x, (M + ε)⁻¹ H x⟫ ≤ ⟪x, H x⟫` for `0 ≤ H ≤ M`. -/
lemma quad_inv_le {M Hh R : H →L[ℂ] H} (hH : 0 ≤ Hh) (hHM : Hh ≤ M) {ε : ℝ} (hε : 0 < ε)
    (hR1 : (M + (ε : ℂ) • (1 : H →L[ℂ] H)) * R = 1) (x : H) :
    RCLike.re ⟪Hh x, R (Hh x)⟫_ℂ ≤ RCLike.re ⟪x, Hh x⟫_ℂ := by
  have hHsa : IsSelfAdjoint Hh := IsSelfAdjoint.of_nonneg hH
  set w := R (Hh x) with hwdef
  have hw : M w + (ε : ℂ) • w = Hh x := by
    have := congrArg (fun T : H →L[ℂ] H => T (Hh x)) hR1
    simpa [hwdef, ContinuousLinearMap.add_apply] using this
  have e1 : RCLike.re ⟪Hh x, w⟫_ℂ = RCLike.re ⟪w, M w⟫_ℂ + ε * ‖w‖ ^ 2 := by
    rw [← hw, inner_add_left, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
      map_add, ← inner_sa (IsSelfAdjoint.of_nonneg (le_trans hH hHM)) w w]
    congr 1
    simp [Complex.mul_re, pow_two]
  have e2 : RCLike.re ⟪w, Hh w⟫_ℂ ≤ RCLike.re ⟪w, M w⟫_ℂ := re_inner_mono hHM w
  have e3 : 0 ≤ RCLike.re ⟪w - x, Hh (w - x)⟫_ℂ := re_inner_nonneg hH _
  have e4 : RCLike.re ⟪w - x, Hh (w - x)⟫_ℂ =
      RCLike.re ⟪w, Hh w⟫_ℂ - 2 * RCLike.re ⟪Hh x, w⟫_ℂ + RCLike.re ⟪x, Hh x⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    have h1 : RCLike.re ⟪x, Hh w⟫_ℂ = RCLike.re ⟪Hh x, w⟫_ℂ := by rw [inner_sa hHsa]
    have h2 : RCLike.re ⟪w, Hh x⟫_ℂ = RCLike.re ⟪Hh x, w⟫_ℂ := by
      rw [← inner_conj_symm w (Hh x)]; exact RCLike.conj_re _
    simp only [map_sub] at *
    linarith
  nlinarith [sq_nonneg ‖w‖]

/-- The bound on `Tr[C R D R C]` in the eigenbasis of `M`, with `C = M − H₁`, `D = M − H₂`. -/
lemma pc_bound {κ : Type*} (f : HilbertBasis κ ℂ H) {M H1 H2 R : H →L[ℂ] H} (m : κ → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hM0 : 0 ≤ M) (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2) (h21 : H2 * H1 = 0)
    (hH1M : H1 ≤ M) (hH2M : H2 ≤ M)
    (hmf : ∀ k, M (f k) = ((m k : ℝ) : ℂ) • f k) (hm0 : ∀ k, 0 ≤ m k) (hSm : Summable m)
    (hH1f : tauD f H1 ≠ ⊤) (hH2f : tauD f H2 ≠ ⊤) (hDf : tauD f (M - H2) ≠ ⊤)
    (hR : R = Ring.inverse (M + (ε : ℂ) • (1 : H →L[ℂ] H))) :
    Summable (fun k => RCLike.re ⟪f k, ((M - H1) * R * (M - H2) * R * (M - H1)) (f k)⟫_ℂ) ∧
    ∑' k, RCLike.re ⟪f k, ((M - H1) * R * (M - H2) * R * (M - H1)) (f k)⟫_ℂ ≤
      ∑' k, (m k ^ 2 / (m k + ε) - 2 * (m k / (m k + ε)) * RCLike.re ⟪f k, H1 (f k)⟫_ℂ
        + RCLike.re ⟪f k, H1 (f k)⟫_ℂ
        - (m k / (m k + ε)) ^ 2 * RCLike.re ⟪f k, H2 (f k)⟫_ℂ) := by
  have hU := isUnit_add_eps hM0 hε
  have hR1 : (M + (ε : ℂ) • (1 : H →L[ℂ] H)) * R = 1 := by rw [hR]; exact Ring.mul_inverse_cancel _ hU
  have hXs : star (M + (ε : ℂ) • (1 : H →L[ℂ] H)) = M + (ε : ℂ) • (1 : H →L[ℂ] H) := by
    rw [star_add, (IsSelfAdjoint.of_nonneg hM0).star_eq, star_smul, star_one]
    simp [Complex.conj_ofReal]
  have hR1' : R * (M + (ε : ℂ) • (1 : H →L[ℂ] H)) = 1 := by rw [hR]; exact Ring.inverse_mul_cancel _ hU
  have hRs : star R = R := by
    have h2 : star R * (M + (ε : ℂ) • (1 : H →L[ℂ] H)) = 1 := by
      have := congrArg star hR1; rwa [star_mul, star_one, hXs] at this
    calc star R = star R * ((M + (ε : ℂ) • (1 : H →L[ℂ] H)) * R) := by rw [hR1, mul_one]
      _ = (star R * (M + (ε : ℂ) • (1 : H →L[ℂ] H))) * R := by rw [mul_assoc]
      _ = R := by rw [h2, one_mul]
  have hRsa : IsSelfAdjoint R := hRs
  have hRf : ∀ k, R (f k) = (((m k + ε)⁻¹ : ℝ) : ℂ) • f k := fun k => by
    rw [hR]; exact (inverse_eigen hM0 hε (hm0 k) (hmf k)).1
  have hH1sa : IsSelfAdjoint H1 := IsSelfAdjoint.of_nonneg hH1
  have hH2sa : IsSelfAdjoint H2 := IsSelfAdjoint.of_nonneg hH2
  have hMsa : IsSelfAdjoint M := IsSelfAdjoint.of_nonneg hM0
  set C := M - H1 with hCdef
  set D := M - H2 with hDdef
  have hCsa : IsSelfAdjoint C := hMsa.sub hH1sa
  have hD0 : 0 ≤ D := sub_nonneg.mpr hH2M
  set h1 : κ → ℝ := fun k => RCLike.re ⟪f k, H1 (f k)⟫_ℂ with hh1
  set h2 : κ → ℝ := fun k => RCLike.re ⟪f k, H2 (f k)⟫_ℂ with hh2
  set α : κ → ℝ := fun k => m k / (m k + ε) with hα
  have hfk : ∀ k, ⟪f k, f k⟫_ℂ = 1 := fun k => by
    rw [inner_self_eq_norm_sq_to_K, f.orthonormal.1 k]; simp
  -- pointwise bound
  have hpt : ∀ k, RCLike.re ⟪f k, (C * R * D * R * C) (f k)⟫_ℂ ≤
      (m k ^ 2 / (m k + ε) - 2 * α k * h1 k + h1 k - α k ^ 2 * h2 k)
        + 2 * (α k * RCLike.re ⟪f k, (H2 * R * H1) (f k)⟫_ℂ) := by
    intro k
    have hmε : 0 < m k + ε := by linarith [hm0 k]
    set y := R (C (f k)) with hy
    -- `R C f = α f − R H₁ f`
    have hRC : y = ((α k : ℝ) : ℂ) • f k - R (H1 (f k)) := by
      rw [hy, hCdef, ContinuousLinearMap.sub_apply, map_sub, hmf k, map_smul, hRf k, smul_smul]
      congr 2
      simp only [hα]; push_cast; field_simp
    -- (P1)+(P2): `⟪f, C R D R C f⟫ ≤ ⟪f, C R C f⟫ − ⟪R C f, H₂ R C f⟫`
    have hP12 : RCLike.re ⟪f k, (C * R * D * R * C) (f k)⟫_ℂ ≤
        RCLike.re ⟪C (f k), y⟫_ℂ - RCLike.re ⟪y, H2 y⟫_ℂ := by
      have e1 : ⟪f k, (C * R * D * R * C) (f k)⟫_ℂ = ⟪y, D y⟫_ℂ := by
        simp only [ContinuousLinearMap.mul_apply]
        rw [inner_sa hCsa, inner_sa hRsa]
      have e2 : ⟪C (f k), y⟫_ℂ = ⟪y, M y⟫_ℂ + (ε : ℂ) * ⟪y, y⟫_ℂ := by
        have hyy : M y + (ε : ℂ) • y = C (f k) := by
          have := congrArg (fun T : H →L[ℂ] H => T (C (f k))) hR1
          simpa [hy, ContinuousLinearMap.add_apply] using this
        rw [← hyy, inner_add_left, inner_smul_left, Complex.conj_ofReal, inner_sa hMsa]
      rw [e1, e2, hDdef, ContinuousLinearMap.sub_apply, inner_sub_right, map_sub, map_add]
      have h0 : 0 ≤ RCLike.re ⟪y, y⟫_ℂ := inner_self_nonneg
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h0 ⊢
      nlinarith [mul_nonneg hε.le h0]
    -- (P3)+(P4): `⟪C f, R C f⟫ ≤ m²/(m+ε) − 2αh₁ + h₁`
    have hP34 : RCLike.re ⟪C (f k), y⟫_ℂ ≤ m k ^ 2 / (m k + ε) - 2 * α k * h1 k + h1 k := by
      have hq := quad_inv_le hH1 hH1M hε hR1 (f k)
      have e3 : ⟪f k, R (H1 (f k))⟫_ℂ = (((m k + ε)⁻¹ : ℝ) : ℂ) * ⟪f k, H1 (f k)⟫_ℂ := by
        rw [inner_sa hRsa, hRf k, inner_smul_left, Complex.conj_ofReal]
      have e4 : ⟪f k, H1 (f k)⟫_ℂ = ((h1 k : ℝ) : ℂ) := inner_real hH1sa (f k)
      have e5 : ⟪H1 (f k), f k⟫_ℂ = ((h1 k : ℝ) : ℂ) := by
        rw [← inner_sa hH1sa]; exact e4
      have E : ⟪C (f k), y⟫_ℂ = ((m k * α k - m k * (m k + ε)⁻¹ * h1 k - α k * h1 k : ℝ) : ℂ)
          + ⟪H1 (f k), R (H1 (f k))⟫_ℂ := by
        rw [hRC, hCdef, ContinuousLinearMap.sub_apply, hmf k]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, hfk, e3, e4, e5]
        push_cast; ring
      rw [E, map_add]
      simp only [RCLike.re_to_complex, Complex.ofReal_re] at hq ⊢
      have hα' : α k = m k * (m k + ε)⁻¹ := by simp only [hα]; rw [div_eq_mul_inv]
      have hm2 : m k ^ 2 / (m k + ε) = m k * α k := by
        rw [hα', div_eq_mul_inv]; ring
      rw [hm2, ← hα']
      have hh1k : (⟪f k, H1 (f k)⟫_ℂ).re = h1 k := rfl
      linarith [hq]
    -- (P5): `⟪y, H₂ y⟫ ≥ α² h₂ − 2α re⟪f, H₂ R H₁ f⟫`
    have hP5 : α k ^ 2 * h2 k - 2 * (α k * RCLike.re ⟪f k, (H2 * R * H1) (f k)⟫_ℂ) ≤
        RCLike.re ⟪y, H2 y⟫_ℂ := by
      set g := R (H1 (f k)) with hg
      have hgg : 0 ≤ RCLike.re ⟪g, H2 g⟫_ℂ := re_inner_nonneg hH2 g
      have e7 : ⟪f k, (H2 * R * H1) (f k)⟫_ℂ = ⟪f k, H2 g⟫_ℂ := rfl
      have e8 : RCLike.re ⟪g, H2 (f k)⟫_ℂ = RCLike.re ⟪f k, H2 g⟫_ℂ := by
        rw [inner_sa hH2sa, ← inner_conj_symm (H2 g) (f k)]; exact RCLike.conj_re _
      have e9 : ⟪f k, H2 (f k)⟫_ℂ = ((h2 k : ℝ) : ℂ) := inner_real hH2sa (f k)
      have E : ⟪y, H2 y⟫_ℂ = ((α k ^ 2 * h2 k : ℝ) : ℂ) - ((α k : ℝ) : ℂ) * ⟪f k, H2 g⟫_ℂ
          - ((α k : ℝ) : ℂ) * ⟪g, H2 (f k)⟫_ℂ + ⟪g, H2 g⟫_ℂ := by
        rw [hRC]
        simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal, e9]
        push_cast; ring
      rw [E, e7]
      simp only [map_add, map_sub, RCLike.re_to_complex, Complex.ofReal_re,
        Complex.re_ofReal_mul] at e8 hgg ⊢
      rw [e8]
      linarith [hgg]
    linarith [hP12, hP34, hP5]
  -- summability of the left side
  have hX0 : 0 ≤ C * R * D * R * C := by
    have e : C * R * D * R * C = star (CFC.sqrt D * R * C) * (CFC.sqrt D * R * C) := by
      rw [star_mul, star_mul, hCsa.star_eq, hRs, (CFC.sqrt_nonneg D).isSelfAdjoint.star_eq]
      conv_lhs => rw [← CFC.sqrt_mul_sqrt_self D hD0]
      simp only [mul_assoc]
    rw [e]; exact star_mul_self_nonneg _
  have hXf : tauD f (C * R * D * R * C) ≠ ⊤ := by
    have e : C * R * D * R * C = star (CFC.sqrt D * R * C) * (CFC.sqrt D * R * C) := by
      rw [star_mul, star_mul, hCsa.star_eq, hRs, (CFC.sqrt_nonneg D).isSelfAdjoint.star_eq]
      conv_lhs => rw [← CFC.sqrt_mul_sqrt_self D hD0]
      simp only [mul_assoc]
    rw [e, tauD_star_mul, ← hsSq_star, star_mul, star_mul, hCsa.star_eq, hRs,
      (CFC.sqrt_nonneg D).isSelfAdjoint.star_eq, ← mul_assoc]
    have hsD : hsSq f (CFC.sqrt D) ≠ ⊤ := by rw [← tauD_eq_hsSq f hD0]; exact hDf
    exact hsSq_ne_top_mul f _ _ hsD
  have hXs : Summable (fun k => RCLike.re ⟪f k, (C * R * D * R * C) (f k)⟫_ℂ) :=
    summable_diag f hX0 hXf
  -- the cross terms
  have hcross1 := cross_trace_zero f R hH1 hH2 h21 hH2f
  set S1 := CFC.sqrt H1 with hS1
  set S2 := CFC.sqrt H2 with hS2
  have hS1s : star S1 = S1 := (CFC.sqrt_nonneg H1).isSelfAdjoint.star_eq
  have hS2s : star S2 = S2 := (CFC.sqrt_nonneg H2).isSelfAdjoint.star_eq
  have hsS2 : hsSq f S2 ≠ ⊤ := by rw [hS2, ← tauD_eq_hsSq f hH2]; exact hH2f
  have hUa : hsSq f (ContinuousLinearMap.adjoint (R * S2)) ≠ ⊤ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hsSq_star]
    exact hsSq_ne_top_mul f _ _ hsS2
  have hVa : hsSq f (S2 * R * H1) ≠ ⊤ := by
    rw [← hsSq_star, star_mul, star_mul, hS2s, hRs, (IsSelfAdjoint.of_nonneg hH1).star_eq,
      ← mul_assoc]
    exact hsSq_ne_top_mul f _ _ hsS2
  have hsw := trace_swap f f (R * S2) (S2 * R * H1) hUa hVa
  have eUV : R * S2 * (S2 * R * H1) = R * H2 * R * H1 := by
    rw [show R * S2 * (S2 * R * H1) = R * (S2 * S2) * R * H1 by simp only [mul_assoc],
      CFC.sqrt_mul_sqrt_self H2 hH2]
  have eVU : S2 * R * H1 * (R * S2) = (S2 * R * S1) * star (S2 * R * S1) := by
    rw [star_mul, star_mul, hS2s, hRs, hS1s]
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self H1 hH1]
    simp only [mul_assoc]
    rfl
  rw [eUV, eVU] at hsw
  have hnn : ∀ k, 0 ≤ RCLike.re ⟪f k, ((S2 * R * S1) * star (S2 * R * S1)) (f k)⟫_ℂ := by
    intro k
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    norm_cast; positivity
  have hcross2 : 0 ≤ RCLike.re (∑' k, ⟪f k, ((S2 * R * S1) * star (S2 * R * S1)) (f k)⟫_ℂ) := by
    have h := Complex.hasSum_re hsw.2
    rw [RCLike.re_to_complex, ← h.tsum_eq]
    exact tsum_nonneg (fun k => by simpa [RCLike.re_to_complex] using hnn k)
  -- `∑ α_k re⟪f_k, H₂ R H₁ f_k⟫ ≤ 0`
  have hW : HasSum (fun k => α k * RCLike.re ⟪f k, (H2 * R * H1) (f k)⟫_ℂ)
      (RCLike.re (0 : ℂ) - ε * RCLike.re (∑' k, ⟪f k, ((S2 * R * S1) * star (S2 * R * S1)) (f k)⟫_ℂ)) := by
    have h1' := Complex.hasSum_re hcross1
    have h2' := (Complex.hasSum_re hsw.1).mul_left ε
    refine (h1'.sub h2').congr_fun (fun k => ?_)
    have hmε : 0 < m k + ε := by linarith [hm0 k]
    have e : ⟪f k, (R * H2 * R * H1) (f k)⟫_ℂ = (((m k + ε)⁻¹ : ℝ) : ℂ) * ⟪f k, (H2 * R * H1) (f k)⟫_ℂ := by
      rw [show (R * H2 * R * H1) (f k) = R ((H2 * R * H1) (f k)) by simp [ContinuousLinearMap.mul_apply]]
      rw [inner_sa hRsa, hRf k, inner_smul_left, Complex.conj_ofReal]
    rw [e]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    have hαk : α k = 1 - ε * (m k + ε)⁻¹ := by
      have hne : m k + ε ≠ 0 := hmε.ne'
      simp only [hα]; field_simp; ring
    rw [hαk]; ring
  have hWle : ∑' k, α k * RCLike.re ⟪f k, (H2 * R * H1) (f k)⟫_ℂ ≤ 0 := by
    rw [hW.tsum_eq, map_zero, zero_sub]
    have := mul_nonneg hε.le hcross2
    linarith
  -- summability of the right side and conclusion
  have hSh1 : Summable h1 := summable_diag f hH1 hH1f
  have hSh2 : Summable h2 := summable_diag f hH2 hH2f
  have hYb : ∀ k, ‖m k ^ 2 / (m k + ε) - 2 * α k * h1 k + h1 k - α k ^ 2 * h2 k‖ ≤
      m k + 3 * h1 k + h2 k := by
    intro k
    have hmε : 0 < m k + ε := by linarith [hm0 k]
    have hh1 : 0 ≤ h1 k := re_inner_nonneg hH1 _
    have hh2 : 0 ≤ h2 k := re_inner_nonneg hH2 _
    have hα0 : 0 ≤ α k := by simp only [hα]; exact div_nonneg (hm0 k) hmε.le
    have hα1 : α k ≤ 1 := by simp only [hα]; rw [div_le_one hmε]; linarith
    have hq0 : 0 ≤ m k ^ 2 / (m k + ε) := by positivity
    have hq1 : m k ^ 2 / (m k + ε) ≤ m k := by rw [div_le_iff₀ hmε]; nlinarith [hm0 k]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hα1 hh1, mul_nonneg hα0 hh1,
      mul_nonneg (mul_nonneg hα0 hα0) hh2, mul_le_mul_of_nonneg_right (mul_le_one₀ hα1 hα0 hα1) hh2]
  have hYs : Summable (fun k => m k ^ 2 / (m k + ε) - 2 * α k * h1 k + h1 k - α k ^ 2 * h2 k) :=
    Summable.of_norm_bounded ((hSm.add (hSh1.mul_left 3)).add hSh2) hYb
  refine ⟨hXs, ?_⟩
  calc ∑' k, RCLike.re ⟪f k, (C * R * D * R * C) (f k)⟫_ℂ
      ≤ ∑' k, ((m k ^ 2 / (m k + ε) - 2 * α k * h1 k + h1 k - α k ^ 2 * h2 k)
          + 2 * (α k * RCLike.re ⟪f k, (H2 * R * H1) (f k)⟫_ℂ)) :=
        Summable.tsum_le_tsum hpt hXs (hYs.add (hW.summable.mul_left 2))
    _ = ∑' k, (m k ^ 2 / (m k + ε) - 2 * α k * h1 k + h1 k - α k ^ 2 * h2 k)
          + 2 * ∑' k, α k * RCLike.re ⟪f k, (H2 * R * H1) (f k)⟫_ℂ := by
        rw [Summable.tsum_add hYs (hW.summable.mul_left 2), tsum_mul_left]
    _ ≤ ∑' k, (m k ^ 2 / (m k + ε) - 2 * α k * h1 k + h1 k - α k ^ 2 * h2 k) := by linarith

lemma psd_sandwich {ι : Type*} (b : HilbertBasis ι ℂ H) {C R D : H →L[ℂ] H} (hCsa : IsSelfAdjoint C)
    (hRs : star R = R) (hD0 : 0 ≤ D) (hDf : tauD b D ≠ ⊤) :
    0 ≤ C * R * D * R * C ∧ tauD b (C * R * D * R * C) ≠ ⊤ := by
  have e : C * R * D * R * C = star (CFC.sqrt D * R * C) * (CFC.sqrt D * R * C) := by
    rw [star_mul, star_mul, hCsa.star_eq, hRs, (CFC.sqrt_nonneg D).isSelfAdjoint.star_eq]
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self D hD0]
    simp only [mul_assoc]
  refine ⟨by rw [e]; exact star_mul_self_nonneg _, ?_⟩
  rw [e, tauD_star_mul, ← hsSq_star, star_mul, star_mul, hCsa.star_eq, hRs,
    (CFC.sqrt_nonneg D).isSelfAdjoint.star_eq, ← mul_assoc]
  have hsD : hsSq b (CFC.sqrt D) ≠ ⊤ := by rw [← tauD_eq_hsSq b hD0]; exact hDf
  exact hsSq_ne_top_mul b _ _ hsD

open Filter Topology in
lemma tannery_U {κ : Type*} (m h1 h2 : κ → ℝ) (hm0 : ∀ k, 0 ≤ m k) (h10 : ∀ k, 0 ≤ h1 k)
    (h20 : ∀ k, 0 ≤ h2 k) (h1m : ∀ k, h1 k ≤ m k) (h2m : ∀ k, h2 k ≤ m k) (hSm : Summable m)
    (hS1 : Summable h1) (hS2 : Summable h2) :
    Tendsto (fun ε : ℝ => ∑' k, (m k ^ 2 / (m k + ε) - 2 * (m k / (m k + ε)) * h1 k + h1 k
        - (m k / (m k + ε)) ^ 2 * h2 k)) (𝓝[>] 0) (𝓝 (∑' k, (m k - (h1 k + h2 k)))) := by
  apply tendsto_tsum_of_dominated_convergence (bound := fun k => m k + 3 * h1 k + h2 k)
    ((hSm.add (hS1.mul_left 3)).add hS2)
  · intro k
    by_cases hmk : m k = 0
    · have hpk : h1 k = 0 := le_antisymm (hmk ▸ h1m k) (h10 k)
      have hnk : h2 k = 0 := le_antisymm (hmk ▸ h2m k) (h20 k)
      have : (fun ε : ℝ => m k ^ 2 / (m k + ε) - 2 * (m k / (m k + ε)) * h1 k + h1 k
          - (m k / (m k + ε)) ^ 2 * h2 k) = fun _ => (0 : ℝ) := by
        funext ε; simp [hmk, hpk, hnk]
      rw [this, hmk, hpk, hnk]; simpa using tendsto_const_nhds
    · have hmpos : 0 < m k := lt_of_le_of_ne (hm0 k) (Ne.symm hmk)
      have hne : m k + 0 ≠ 0 := by linarith
      have hc : ContinuousAt (fun ε : ℝ => m k ^ 2 / (m k + ε) - 2 * (m k / (m k + ε)) * h1 k
          + h1 k - (m k / (m k + ε)) ^ 2 * h2 k) 0 := by
        have hd : ContinuousAt (fun ε : ℝ => m k / (m k + ε)) 0 :=
          continuousAt_const.div (continuousAt_const.add continuousAt_id) hne
        have hd2 : ContinuousAt (fun ε : ℝ => m k ^ 2 / (m k + ε)) 0 :=
          continuousAt_const.div (continuousAt_const.add continuousAt_id) hne
        exact ((hd2.sub ((continuousAt_const.mul hd).mul continuousAt_const)).add
          continuousAt_const).sub ((hd.pow 2).mul continuousAt_const)
      have h0 : m k ^ 2 / (m k + 0) - 2 * (m k / (m k + 0)) * h1 k + h1 k
          - (m k / (m k + 0)) ^ 2 * h2 k = m k - (h1 k + h2 k) := by
        rw [add_zero, div_self hmk, pow_two, mul_self_div_self]; ring
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rw [h0] at this
      exact this
  · filter_upwards [self_mem_nhdsWithin] with ε hε k
    have hmε : 0 < m k + ε := by linarith [hm0 k, Set.mem_Ioi.mp hε]
    have hh1 := h10 k
    have hh2 := h20 k
    have hα0 : 0 ≤ m k / (m k + ε) := div_nonneg (hm0 k) hmε.le
    have hα1 : m k / (m k + ε) ≤ 1 := by rw [div_le_one hmε]; linarith [Set.mem_Ioi.mp hε]
    have hq0 : 0 ≤ m k ^ 2 / (m k + ε) := by positivity
    have hq1 : m k ^ 2 / (m k + ε) ≤ m k := by rw [div_le_iff₀ hmε]; nlinarith [hm0 k, Set.mem_Ioi.mp hε]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hα1 hh1, mul_nonneg hα0 hh1,
      mul_nonneg (mul_nonneg hα0 hα0) hh2,
      mul_le_mul_of_nonneg_right (mul_le_one₀ hα1 hα0 hα1) hh2]

lemma eig_nonneg' {ι : Type*} {A : H →L[ℂ] H} (hA : 0 ≤ A) (u : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (hu : IsEigenbasis A u a) (i : ι) : RCLike.re ⟪u i, A (u i)⟫_ℂ = a i ∧ 0 ≤ a i := by
  have h : RCLike.re ⟪u i, A (u i)⟫_ℂ = a i := by
    rw [hu i, inner_smul_right, inner_self_eq_norm_sq_to_K, u.orthonormal.1 i]; simp
  exact ⟨h, h ▸ re_inner_nonneg hA _⟩


open Filter Topology in
theorem min_le_hm (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hAtr : IsModulusTraceClass A)
    (hB : 0 ≤ B) (hBtr : IsModulusTraceClass B)
    {ι κ' : Type*} (u : HilbertBasis ι ℂ H) (a : ι → ℝ) (hu : IsEigenbasis A u a)
    (v : HilbertBasis κ' ℂ H) (b : κ' → ℝ) (hv : IsEigenbasis B v b)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    (basisOperatorTrace (MultiQHT.opMin A B)).re ≤ classicalHM s (nsP a u v) (nsQ u b v) := by
  have hT := main46 A B hA hAtr hB hBtr
  have hDsa : IsSelfAdjoint (A - B) :=
    (IsSelfAdjoint.of_nonneg hA).sub (IsSelfAdjoint.of_nonneg hB)
  have hHp0 : 0 ≤ (A - B)⁺ := CFC.posPart_nonneg _
  have hHn0 : 0 ≤ (A - B)⁻ := CFC.negPart_nonneg _
  have hpn : (A - B)⁺ * (A - B)⁻ = 0 := CFC.posPart_mul_negPart _
  have hnp : (A - B)⁻ * (A - B)⁺ = 0 := by
    have := congrArg star hpn
    rwa [star_mul, (IsSelfAdjoint.of_nonneg hHp0).star_eq, (IsSelfAdjoint.of_nonneg hHn0).star_eq,
      star_zero] at this
  have hD : (A - B)⁺ - (A - B)⁻ = A - B := CFC.posPart_sub_negPart _ hDsa
  have habs : CFC.abs (A - B) = (A - B)⁺ + (A - B)⁻ := (CFC.posPart_add_negPart _ hDsa).symm
  set Hp := (A - B)⁺ with hHpdef
  set Hn := (A - B)⁻ with hHndef
  have hHn' : Hn = Hp - (A - B) := by rw [← hD]; abel
  have hMB : MultiQHT.opMax A B = B + Hp := by
    unfold MultiQHT.opMax
    rw [habs, hHn']
    have h2 : A + B + (Hp + (Hp - (A - B))) = (2 : ℂ) • (B + Hp) := by rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  have hmin : MultiQHT.opMin A B = (B + Hp) - Hp - Hn := by
    unfold MultiQHT.opMin
    rw [habs, hHn']
    have h2 : A + B - (Hp + (Hp - (A - B))) = (2 : ℂ) • (B + Hp - Hp - (Hp - (A - B))) := by
      rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  set M := MultiQHT.opMax A B with hMdef
  rw [← hMB] at hmin
  have hA' : A = M - Hn := by rw [hMB, hHn']; abel
  have hB' : B = M - Hp := by rw [hMB]; abel
  have hM0 : 0 ≤ M := by rw [hMB]; exact add_nonneg hB hHp0
  have hMsa : IsSelfAdjoint M := IsSelfAdjoint.of_nonneg hM0
  -- the reference basis
  obtain ⟨e, he⟩ : ∃ e : HilbertBasis (basisIndex ℂ H) ℂ H, e = referenceBasis := ⟨_, rfl⟩
  have htr : ∀ T : H →L[ℂ] H, basisOperatorTrace T = ∑' i, ⟪e i, T (e i)⟫_ℂ := by
    intro T; rw [he]; rfl
  have hAf : tauD e A ≠ ⊤ := by rw [he]; exact tauD_ref_ne_top hA hAtr
  have hBf : tauD e B ≠ ⊤ := by rw [he]; exact tauD_ref_ne_top hB hBtr
  have hHpf : tauD e Hp ≠ ⊤ := tauD_posPart_ne_top e hA hB hAf
  have hHnf : tauD e Hn ≠ ⊤ := tauD_negPart_ne_top e hA hB hBf
  have hMf : tauD e M ≠ ⊤ := by
    rw [hMB, tauD_add e hB hHp0]; exact ENNReal.add_ne_top.mpr ⟨hBf, hHpf⟩
  obtain ⟨κ, f, m, hmf, hm0⟩ := eigen_basis_of_tauD e hM0 hMf
  have hMf' : tauD f M ≠ ⊤ := by rwa [← tauD_basis e f hM0]
  have hHpf' : tauD f Hp ≠ ⊤ := by rwa [← tauD_basis e f hHp0]
  have hHnf' : tauD f Hn ≠ ⊤ := by rwa [← tauD_basis e f hHn0]
  set hp : κ → ℝ := fun k => RCLike.re ⟪f k, Hp (f k)⟫_ℂ with hhpdef
  set hn : κ → ℝ := fun k => RCLike.re ⟪f k, Hn (f k)⟫_ℂ with hhndef
  have hmdiag : ∀ k, RCLike.re ⟪f k, M (f k)⟫_ℂ = m k := by
    intro k
    rw [hmf k, inner_smul_right, inner_self_eq_norm_sq_to_K, f.orthonormal.1 k]
    simp
  have hSm : Summable m := (summable_diag f hM0 hMf').congr hmdiag
  have hShp : Summable hp := summable_diag f hHp0 hHpf'
  have hShn : Summable hn := summable_diag f hHn0 hHnf'
  have hp0 : ∀ k, 0 ≤ hp k := fun k => re_inner_nonneg hHp0 _
  have hn0 : ∀ k, 0 ≤ hn k := fun k => re_inner_nonneg hHn0 _
  have hHpM : Hp ≤ M := by rw [← sub_nonneg, ← hB']; exact hB
  have hHnM : Hn ≤ M := by rw [← sub_nonneg, ← hA']; exact hA
  have hpm : ∀ k, hp k ≤ m k := by
    intro k; rw [← hmdiag k]; exact re_inner_mono hHpM _
  have hnm : ∀ k, hn k ≤ m k := by
    intro k; rw [← hmdiag k]; exact re_inner_mono hHnM _
  -- the trace of `A ∧ B`
  have hmintr : basisOperatorTrace (MultiQHT.opMin A B) = ((∑' k, (m k - (hp k + hn k)) : ℝ) : ℂ) := by
    rw [hmin, htr]
    have h1 := hasSum_diag_nonneg e hM0 hMf
    have h2 := hasSum_diag_nonneg e hHp0 hHpf
    have h3 := hasSum_diag_nonneg e hHn0 hHnf
    have h4 := (h1.sub h2).sub h3
    have e4 : (fun i => ⟪e i, (M - Hp - Hn) (e i)⟫_ℂ) =
        fun i => ⟪e i, M (e i)⟫_ℂ - ⟪e i, Hp (e i)⟫_ℂ - ⟪e i, Hn (e i)⟫_ℂ := by
      funext i; simp [inner_sub_right]
    rw [e4, h4.tsum_eq]
    rw [← tauD_toReal e hM0 hMf, ← tauD_toReal e hHp0 hHpf, ← tauD_toReal e hHn0 hHnf,
      tauD_basis e f hM0, tauD_basis e f hHp0, tauD_basis e f hHn0,
      tauD_toReal f hM0 hMf', tauD_toReal f hHp0 hHpf', tauD_toReal f hHn0 hHnf',
      tsum_congr hmdiag]
    rw [hSm.tsum_sub (hShp.add hShn), hShp.tsum_add hShn]
    push_cast; ring
  have hAsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  have hBsa : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg hB
  have ha0 : ∀ i, 0 ≤ a i := fun i => (eig_nonneg' hA u a hu i).2
  have hb0 : ∀ j, 0 ≤ b j := fun j => (eig_nonneg' hB v b hv j).2
  have hAfu : tauD u A ≠ ⊤ := by rwa [← tauD_basis e u hA]
  have hAs : Summable a := (summable_diag u hA hAfu).congr (fun i => (eig_nonneg' hA u a hu i).1)
  set U2 : ℝ → ℝ := fun ε => ∑' k, (m k ^ 2 / (m k + ε) - 2 * (m k / (m k + ε)) * hp k + hp k
      - (m k / (m k + ε)) ^ 2 * hn k) with hU2def
  set U3 : ℝ → ℝ := fun ε => ∑' k, (m k ^ 2 / (m k + ε) - 2 * (m k / (m k + ε)) * hn k + hn k
      - (m k / (m k + ε)) ^ 2 * hp k) with hU3def
  have key : ∀ ε : ℝ, 0 < ε →
      2 * (basisOperatorTrace (A * Ring.inverse (M + (ε : ℂ) • 1) * B)).re
        - (1 - s) * U2 ε - s * U3 ε ≤ classicalHM s (nsP a u v) (nsQ u b v) := by
    intro ε hε
    set R := Ring.inverse (M + (ε : ℂ) • (1 : H →L[ℂ] H)) with hRdef
    have hU := isUnit_add_eps hM0 hε
    have hR1 : (M + (ε : ℂ) • (1 : H →L[ℂ] H)) * R = 1 := Ring.mul_inverse_cancel _ hU
    have hXs : star (M + (ε : ℂ) • (1 : H →L[ℂ] H)) = M + (ε : ℂ) • (1 : H →L[ℂ] H) := by
      rw [star_add, hMsa.star_eq, star_smul, star_one]
      simp [Complex.conj_ofReal]
    have hRs : star R = R := by
      have h2 : star R * (M + (ε : ℂ) • (1 : H →L[ℂ] H)) = 1 := by
        have := congrArg star hR1; rwa [star_mul, star_one, hXs] at this
      calc star R = star R * ((M + (ε : ℂ) • (1 : H →L[ℂ] H)) * R) := by rw [hR1, mul_one]
        _ = (star R * (M + (ε : ℂ) • (1 : H →L[ℂ] H))) * R := by rw [mul_assoc]
        _ = R := by rw [h2, one_mul]
    have hRsa : IsSelfAdjoint R := hRs
    -- t1 : `Re Tr[A R B]` in the eigenbasis of `A`
    have hsqA : hsSq e (CFC.sqrt A) ≠ ⊤ := by rw [← tauD_eq_hsSq e hA]; exact hAf
    have hUa : hsSq e (ContinuousLinearMap.adjoint (CFC.sqrt A)) ≠ ⊤ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq]
      exact hsqA
    have hVa : hsSq e (CFC.sqrt A * (R * B)) ≠ ⊤ := by
      rw [← hsSq_star, star_mul, (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq]
      exact hsSq_ne_top_mul e _ _ hsqA
    have hfac : CFC.sqrt A * (CFC.sqrt A * (R * B)) = A * R * B := by
      rw [← mul_assoc, CFC.sqrt_mul_sqrt_self A hA, mul_assoc]
    have hbc := trace_basis_change e u (CFC.sqrt A) (CFC.sqrt A * (R * B)) hUa hVa
    rw [hfac] at hbc
    have hUa' : hsSq u (ContinuousLinearMap.adjoint (CFC.sqrt A)) ≠ ⊤ := by rwa [← hsSq_basis e u]
    have hVa' : hsSq u (CFC.sqrt A * (R * B)) ≠ ⊤ := by rwa [← hsSq_basis e u]
    have hsu := (trace_swap u u (CFC.sqrt A) (CFC.sqrt A * (R * B)) hUa' hVa').1
    rw [hfac] at hsu
    have htrABR : basisOperatorTrace (A * R * B) = ∑' i, ⟪u i, (A * R * B) (u i)⟫_ℂ := by
      rw [htr]; exact hbc.tsum_eq
    have hsu' : HasSum (fun i => ⟪u i, (A * R * B) (u i)⟫_ℂ) (basisOperatorTrace (A * R * B)) := by
      rw [htrABR, hsu.tsum_eq]; exact hsu
    have ht1 : HasSum (fun i => a i * RCLike.re ⟪u i, (R * B) (u i)⟫_ℂ)
        (basisOperatorTrace (A * R * B)).re := by
      refine (Complex.hasSum_re hsu').congr_fun (fun i => ?_)
      rw [show (A * R * B) (u i) = A ((R * B) (u i)) by simp [ContinuousLinearMap.mul_apply],
        inner_sa hAsa, hu i, inner_smul_left, Complex.conj_ofReal]
      simp [Complex.re_ofReal_mul]
    -- t2 : `Tr[B R A R B]` in the eigenbasis of `B`
    have hAfA : tauD v A ≠ ⊤ := by rwa [← tauD_basis e v hA]
    obtain ⟨hX0, hXfv⟩ := psd_sandwich v hBsa hRs hA hAfA
    have hX2 : ∀ j, RCLike.re ⟪v j, (B * R * A * R * B) (v j)⟫_ℂ =
        b j ^ 2 * RCLike.re ⟪R (v j), A (R (v j))⟫_ℂ := by
      intro j
      simp only [ContinuousLinearMap.mul_apply]
      rw [inner_sa hBsa, hv j]
      simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [inner_sa hRsa]
      simp only [RCLike.re_to_complex, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      ring
    have ht2 : HasSum (fun j => b j ^ 2 * RCLike.re ⟪R (v j), A (R (v j))⟫_ℂ)
        (∑' j, RCLike.re ⟪v j, (B * R * A * R * B) (v j)⟫_ℂ) := by
      have := (summable_diag v hX0 hXfv).hasSum
      exact this.congr_fun (fun j => (hX2 j).symm)
    have hXff : tauD f (B * R * A * R * B) ≠ ⊤ := by rwa [← tauD_basis v f hX0]
    have ht2eq : ∑' j, RCLike.re ⟪v j, (B * R * A * R * B) (v j)⟫_ℂ =
        ∑' k, RCLike.re ⟪f k, (B * R * A * R * B) (f k)⟫_ℂ := by
      rw [← tauD_toReal v hX0 hXfv, ← tauD_toReal f hX0 hXff, tauD_basis v f hX0]
    have hpc2 := pc_bound f m hε hM0 hHp0 hHn0 hnp hHpM hHnM hmf hm0 hSm hHpf' hHnf'
      (by rw [← hA']; rwa [← tauD_basis e f hA]) hRdef
    rw [← hB', ← hA'] at hpc2
    -- t3 : `Tr[A R B R A]` in the eigenbasis of `A`
    have hBfu : tauD u B ≠ ⊤ := by rwa [← tauD_basis e u hB]
    obtain ⟨hY0, hYfu⟩ := psd_sandwich u hAsa hRs hB hBfu
    have hY3 : ∀ i, RCLike.re ⟪u i, (A * R * B * R * A) (u i)⟫_ℂ =
        a i ^ 2 * RCLike.re ⟪R (u i), B (R (u i))⟫_ℂ := by
      intro i
      simp only [ContinuousLinearMap.mul_apply]
      rw [inner_sa hAsa, hu i]
      simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [inner_sa hRsa]
      simp only [RCLike.re_to_complex, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      ring
    have ht3 : HasSum (fun i => a i ^ 2 * RCLike.re ⟪R (u i), B (R (u i))⟫_ℂ)
        (∑' i, RCLike.re ⟪u i, (A * R * B * R * A) (u i)⟫_ℂ) := by
      have := (summable_diag u hY0 hYfu).hasSum
      exact this.congr_fun (fun i => (hY3 i).symm)
    have hYff : tauD f (A * R * B * R * A) ≠ ⊤ := by rwa [← tauD_basis u f hY0]
    have ht3eq : ∑' i, RCLike.re ⟪u i, (A * R * B * R * A) (u i)⟫_ℂ =
        ∑' k, RCLike.re ⟪f k, (A * R * B * R * A) (f k)⟫_ℂ := by
      rw [← tauD_toReal u hY0 hYfu, ← tauD_toReal f hY0 hYff, tauD_basis u f hY0]
    have hpc3 := pc_bound f m hε hM0 hHn0 hHp0 hpn hHnM hHpM hmf hm0 hSm hHnf' hHpf'
      (by rw [← hB']; rwa [← tauD_basis e f hB]) hRdef
    rw [← hA', ← hB'] at hpc3
    -- combine
    have hsr := sr_bound u a hu ha0 v b hv hb0 hAs hBsa s hs0 hs1 R hRsa ht1 ht2 ht3
    rw [ht2eq, ht3eq] at hsr
    have h2 := hpc2.2
    have h3 := hpc3.2
    have h1s : 0 < 1 - s := by linarith
    have : (1 - s) * ∑' k, RCLike.re ⟪f k, (B * R * A * R * B) (f k)⟫_ℂ ≤ (1 - s) * U2 ε :=
      mul_le_mul_of_nonneg_left h2 h1s.le
    have : s * ∑' k, RCLike.re ⟪f k, (A * R * B * R * A) (f k)⟫_ℂ ≤ s * U3 ε :=
      mul_le_mul_of_nonneg_left h3 hs0.le
    linarith
  -- the limit
  have hTre := (Complex.continuous_re.tendsto _).comp hT
  have hlim2 : Tendsto U2 (𝓝[>] 0) (𝓝 (∑' k, (m k - (hp k + hn k)))) :=
    tannery_U m hp hn hm0 hp0 hn0 hpm hnm hSm hShp hShn
  have hlim3' := tannery_U m hn hp hm0 hn0 hp0 hnm hpm hSm hShn hShp
  have hlim3 : Tendsto U3 (𝓝[>] 0) (𝓝 (∑' k, (m k - (hp k + hn k)))) := by
    have e : (∑' k, (m k - (hn k + hp k))) = ∑' k, (m k - (hp k + hn k)) := by
      congr 1; funext k; ring
    rw [← e]; exact hlim3'
  have hcomb := ((hTre.const_mul 2).sub (hlim2.const_mul (1 - s))).sub (hlim3.const_mul s)
  have hle := le_of_tendsto hcomb (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact key ε hε)
  rw [hmintr] at hle ⊢
  simp only [Function.comp, Complex.ofReal_re] at hle ⊢
  linarith


/-! ## Functional calculus on eigenvectors, and the bound `HM_s ≤ Tr[A^{1−s} B^s]` -/

lemma aeval_eigen {A : H →L[ℂ] H} {x : H} {a : ℝ} (hx : A x = (a : ℂ) • x) (p : Polynomial ℝ) :
    (Polynomial.aeval A p) x = ((p.eval a : ℝ) : ℂ) • x := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [Polynomial.aeval_C, Polynomial.eval_C]
    rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply]
    rfl
  | add p q hp hq => simp [map_add, hp, hq, add_smul]
  | monomial n c ih =>
    have e : Polynomial.C c * Polynomial.X ^ (n + 1) = (Polynomial.C c * Polynomial.X ^ n) * Polynomial.X := by
      ring
    rw [e, map_mul, Polynomial.aeval_X, ContinuousLinearMap.mul_apply, hx, map_smul, ih, smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    push_cast; ring

lemma cfc_eigen {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {x : H} {a : ℝ} (hx : A x = (a : ℂ) • x)
    (f : ℝ → ℝ) (hf : Continuous f) : cfc f A x = ((f a : ℝ) : ℂ) • x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  haveI : Nontrivial H := ⟨⟨x, 0, hx0⟩⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have ha : a ∈ Set.Icc (-‖A‖) ‖A‖ := by
    have h1 : ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
    rw [hx, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
    have : |a| ≤ ‖A‖ := le_of_mul_le_mul_right h1 hxpos
    exact abs_le.mp this
  have hspec : ∀ t ∈ spectrum ℝ A, t ∈ Set.Icc (-‖A‖) ‖A‖ := by
    intro t ht
    have := spectrum.subset_closedBall_norm (𝕜 := ℝ) A ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    exact abs_le.mp this
  have key : ∀ ε : ℝ, 0 < ε → ‖cfc f A x - ((f a : ℝ) : ℂ) • x‖ ≤ 2 * ε * ‖x‖ := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-‖A‖) ‖A‖ f hf.continuousOn ε hε
    have h1 : ‖cfc f A - cfc (fun t => p.eval t) A‖ ≤ ε := by
      rw [← cfc_sub f (fun t => p.eval t) A]
      refine norm_cfc_le hε.le (fun t ht => ?_)
      have := hp t (hspec t ht)
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact this.le
    have h2 : cfc (fun t => p.eval t) A = Polynomial.aeval A p := cfc_polynomial p A
    have h3 := aeval_eigen hx p
    have hpa : |p.eval a - f a| < ε := hp a ha
    have e : cfc f A x - ((f a : ℝ) : ℂ) • x =
        (cfc f A - cfc (fun t => p.eval t) A) x + (((p.eval a - f a : ℝ)) : ℂ) • x := by
      rw [ContinuousLinearMap.sub_apply, h2, h3]
      push_cast
      rw [sub_smul]; abel
    rw [e]
    calc ‖(cfc f A - cfc (fun t => p.eval t) A) x + (((p.eval a - f a : ℝ)) : ℂ) • x‖
        ≤ ‖(cfc f A - cfc (fun t => p.eval t) A) x‖ + ‖(((p.eval a - f a : ℝ)) : ℂ) • x‖ :=
          norm_add_le _ _
      _ ≤ ε * ‖x‖ + ε * ‖x‖ := by
          gcongr
          · exact ((cfc f A - cfc (fun t => p.eval t) A).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right hpa.le (norm_nonneg _)
      _ = 2 * ε * ‖x‖ := by ring
  have h0 : ‖cfc f A x - ((f a : ℝ) : ℂ) • x‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra hcon
    push_neg at hcon
    set d := ‖cfc f A x - ((f a : ℝ) : ℂ) • x‖
    have hε : 0 < d / (4 * ‖x‖) := by positivity
    have := key _ hε
    have e : 2 * (d / (4 * ‖x‖)) * ‖x‖ = d / 2 := by field_simp; ring
    rw [e] at this
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

lemma rpow_eigen {A : H →L[ℂ] H} (hA : 0 ≤ A) {x : H} {a : ℝ} (hx : A x = (a : ℂ) • x)
    {r : ℝ} (hr : 0 < r) : (A ^ r) x = (((a ^ r : ℝ)) : ℂ) • x := by
  rw [CFC.rpow_eq_cfc_real hA]
  exact cfc_eigen (IsSelfAdjoint.of_nonneg hA) hx _ (Real.continuous_rpow_const hr.le)

lemma hmean_le_gm (s a b c : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : hmean s (a * c) (b * c) ≤ a ^ (1 - s) * b ^ s * c := by
  unfold hmean
  split_ifs with h
  · positivity
  · have ha' : 0 < a := lt_of_le_of_ne ha (fun h' => h (by rw [← h']; ring))
    have hb' : 0 < b := lt_of_le_of_ne hb (fun h' => h (by rw [← h']; ring))
    have hc' : 0 < c := lt_of_le_of_ne hc (fun h' => h (by rw [← h']; ring))
    have h1s : 0 < 1 - s := by linarith
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hs0.le h1s.le ha hb (by ring : s + (1 - s) = 1)
    have hprod : a ^ (1 - s) * b ^ s * (a ^ s * b ^ (1 - s)) = a * b := by
      have e1 : a ^ (1 - s) * a ^ s = a := by
        rw [← Real.rpow_add ha']; simp
      have e2 : b ^ s * b ^ (1 - s) = b := by
        rw [← Real.rpow_add hb']; simp
      calc a ^ (1 - s) * b ^ s * (a ^ s * b ^ (1 - s)) = (a ^ (1 - s) * a ^ s) * (b ^ s * b ^ (1 - s)) := by ring
        _ = a * b := by rw [e1, e2]
    have hD : 0 < s * a + (1 - s) * b := by positivity
    have hG : 0 ≤ a ^ (1 - s) * b ^ s := by positivity
    have e : a * c * (b * c) / (s * (a * c) + (1 - s) * (b * c)) = c * (a * b / (s * a + (1 - s) * b)) := by
      field_simp
    rw [e]
    have hq : a * b / (s * a + (1 - s) * b) ≤ a ^ (1 - s) * b ^ s := by
      rw [div_le_iff₀ hD]
      calc a * b = a ^ (1 - s) * b ^ s * (a ^ s * b ^ (1 - s)) := hprod.symm
        _ ≤ a ^ (1 - s) * b ^ s * (s * a + (1 - s) * b) := mul_le_mul_of_nonneg_left hamgm hG
    calc c * (a * b / (s * a + (1 - s) * b)) ≤ c * (a ^ (1 - s) * b ^ s) :=
          mul_le_mul_of_nonneg_left hq hc
      _ = a ^ (1 - s) * b ^ s * c := by ring

lemma hmean_le_min (s x y : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    hmean s x y ≤ 1 / min s (1 - s) * min x y := by
  have h1s : 0 < 1 - s := by linarith
  have hμ : 0 < min s (1 - s) := lt_min hs0 h1s
  unfold hmean
  split_ifs with h
  · have : 0 ≤ min x y := le_min hx hy
    positivity
  · have hx' : 0 < x := lt_of_le_of_ne hx (fun h' => h (by rw [← h']; ring))
    have hy' : 0 < y := lt_of_le_of_ne hy (fun h' => h (by rw [← h']; ring))
    have hD : 0 < s * x + (1 - s) * y := by positivity
    rw [div_le_iff₀ hD, one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hμ]
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy]
      have : min s (1 - s) ≤ 1 - s := min_le_right _ _
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hx hy), mul_pos hx' hx', mul_pos hx' hs0]
    · rw [min_eq_right hxy]
      have : min s (1 - s) ≤ s := min_le_left _ _
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hx hy), mul_pos hy' hy', mul_pos hy' h1s]

lemma nsP_summable {ι κ' : Type*} (u : HilbertBasis ι ℂ H) (v : HilbertBasis κ' ℂ H) (a : ι → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hAs : Summable a) : Summable (nsP a u v) := by
  have hfib : ∀ i, HasSum (fun j => nsP a u v (i, j)) (a i) := by
    intro i
    have h := (parseval_hasSum v (u i)).mul_left (a i)
    rw [u.orthonormal.1 i, one_pow, mul_one] at h
    refine h.congr_fun (fun j => ?_)
    simp only [nsP, overlap]; rw [norm_inner_symm]
  exact (summable_prod_of_nonneg (fun p => by simp only [nsP, overlap]; have := ha0 p.1; positivity)).mpr
    ⟨fun i => (hfib i).summable, hAs.congr (fun i => (hfib i).tsum_eq.symm)⟩

lemma hm_le_minerr {ι κ' : Type*} (u : HilbertBasis ι ℂ H) (v : HilbertBasis κ' ℂ H) (a : ι → ℝ)
    (b : κ' → ℝ) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ j, 0 ≤ b j) (hAs : Summable a)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    classicalHM s (nsP a u v) (nsQ u b v) ≤
      1 / min s (1 - s) * classicalMinErr (nsP a u v) (nsQ u b v) := by
  have hP := nsP_summable u v a ha0 hAs
  have hP0 : ∀ p, 0 ≤ nsP a u v p := fun p => by simp only [nsP, overlap]; have := ha0 p.1; positivity
  have hQ0 : ∀ p, 0 ≤ nsQ u b v p := fun p => by simp only [nsQ, overlap]; have := hb0 p.2; positivity
  have hF0 : ∀ p, 0 ≤ hmean s (nsP a u v p) (nsQ u b v p) := fun p =>
    hmean_nonneg' s _ _ hs0 hs1 (hP0 p) (hQ0 p)
  have hF : Summable (fun p => hmean s (nsP a u v p) (nsQ u b v p)) :=
    Summable.of_nonneg_of_le hF0 (fun p => hmean_le_left s _ _ hs0 hs1 (hP0 p) (hQ0 p))
      (hP.div_const _)
  have hM : Summable (fun p => min (nsP a u v p) (nsQ u b v p)) :=
    Summable.of_nonneg_of_le (fun p => le_min (hP0 p) (hQ0 p)) (fun p => min_le_left _ _) hP
  unfold classicalHM classicalMinErr
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun p => hmean_le_min s _ _ hs0 hs1 (hP0 p) (hQ0 p)) hF
    (hM.mul_left _)

theorem hm_le_trpow (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hAtr : IsModulusTraceClass A)
    (hB : 0 ≤ B) (hBtr : IsModulusTraceClass B)
    {ι κ' : Type*} (u : HilbertBasis ι ℂ H) (a : ι → ℝ) (hu : IsEigenbasis A u a)
    (v : HilbertBasis κ' ℂ H) (b : κ' → ℝ) (hv : IsEigenbasis B v b)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    classicalHM s (nsP a u v) (nsQ u b v) ≤
      (basisOperatorTrace (QChernoff.Trace.qPow A (1 - s) * QChernoff.Trace.qPow B s)).re := by
  have h1s : 0 < 1 - s := by linarith
  have hq1 : QChernoff.Trace.qPow A (1 - s) = A ^ (1 - s) := by
    unfold QChernoff.Trace.qPow; rw [if_neg h1s.ne']
  have hq2 : QChernoff.Trace.qPow B s = B ^ s := by
    unfold QChernoff.Trace.qPow; rw [if_neg hs0.ne']
  rw [hq1, hq2]
  obtain ⟨e, he⟩ : ∃ e : HilbertBasis (basisIndex ℂ H) ℂ H, e = referenceBasis := ⟨_, rfl⟩
  have htr : ∀ T : H →L[ℂ] H, basisOperatorTrace T = ∑' i, ⟪e i, T (e i)⟫_ℂ := by
    intro T; rw [he]; rfl
  have hAf : tauD e A ≠ ⊤ := by rw [he]; exact tauD_ref_ne_top hA hAtr
  have hBf : tauD e B ≠ ⊤ := by rw [he]; exact tauD_ref_ne_top hB hBtr
  have ha0 : ∀ i, 0 ≤ a i := fun i => (eig_nonneg' hA u a hu i).2
  have hb0 : ∀ j, 0 ≤ b j := fun j => (eig_nonneg' hB v b hv j).2
  have hAfu : tauD u A ≠ ⊤ := by rwa [← tauD_basis e u hA]
  have hAs : Summable a := (summable_diag u hA hAfu).congr (fun i => (eig_nonneg' hA u a hu i).1)
  obtain ⟨U, V, hUV, hU, hV⟩ := exists_hs_factor e hA hB hAf hBf h1s hs0 (by ring : (1 - s) + s = 1)
  have hbc := trace_basis_change e u U V hU hV
  rw [hUV] at hbc
  have hU' : hsSq u (ContinuousLinearMap.adjoint U) ≠ ⊤ := by rwa [← hsSq_basis e u]
  have hV' : hsSq u V ≠ ⊤ := by rwa [← hsSq_basis e u]
  have hsu := (trace_swap u u U V hU' hV').1
  rw [hUV] at hsu
  have hT : HasSum (fun i => ⟪u i, (A ^ (1 - s) * B ^ s) (u i)⟫_ℂ)
      (basisOperatorTrace (A ^ (1 - s) * B ^ s)) := by
    rw [htr, hbc.tsum_eq, hsu.tsum_eq]; exact hsu
  have hAr : ∀ i, (A ^ (1 - s)) (u i) = (((a i) ^ (1 - s) : ℝ) : ℂ) • u i := fun i =>
    rpow_eigen hA (hu i) h1s
  have hBr : IsEigenbasis (B ^ s) v (fun j => b j ^ s) := fun j => rpow_eigen hB (hv j) hs0
  have hArsa : IsSelfAdjoint (A ^ (1 - s)) := (CFC.rpow_nonneg : 0 ≤ A ^ (1 - s)).isSelfAdjoint
  have hterm : ∀ i, (⟪u i, (A ^ (1 - s) * B ^ s) (u i)⟫_ℂ).re =
      (a i) ^ (1 - s) * RCLike.re ⟪u i, (B ^ s) (u i)⟫_ℂ := by
    intro i
    rw [ContinuousLinearMap.mul_apply, inner_sa hArsa, hAr i, inner_smul_left, Complex.conj_ofReal,
      Complex.re_ofReal_mul]
    rfl
  have hT' := Complex.hasSum_re hT
  set GM : ι × κ' → ℝ := fun p => (a p.1) ^ (1 - s) * (b p.2) ^ s * ‖⟪u p.1, v p.2⟫_ℂ‖ ^ 2
    with hGMdef
  have hGMfib : ∀ i, HasSum (fun j => GM (i, j))
      ((a i) ^ (1 - s) * RCLike.re ⟪u i, (B ^ s) (u i)⟫_ℂ) := by
    intro i
    have h := (quad_eigen v (fun j => b j ^ s) hBr (u i)).mul_left ((a i) ^ (1 - s))
    refine h.congr_fun (fun j => ?_)
    simp only [hGMdef]; rw [norm_inner_symm]; ring
  have hGM0 : ∀ p, 0 ≤ GM p := fun p => by
    simp only [hGMdef]; have := ha0 p.1; have := hb0 p.2; positivity
  have hGM : Summable GM :=
    (summable_prod_of_nonneg hGM0).mpr ⟨fun i => (hGMfib i).summable,
      hT'.summable.congr (fun i => by rw [(hGMfib i).tsum_eq]; exact hterm i)⟩
  have hGMsum : ∑' p, GM p = (basisOperatorTrace (A ^ (1 - s) * B ^ s)).re := by
    rw [hGM.tsum_prod' (fun i => (hGMfib i).summable), tsum_congr (fun i => (hGMfib i).tsum_eq),
      ← hT'.tsum_eq]
    exact tsum_congr (fun i => (hterm i).symm)
  have hP := nsP_summable u v a ha0 hAs
  have hP0 : ∀ p, 0 ≤ nsP a u v p := fun p => by simp only [nsP, overlap]; have := ha0 p.1; positivity
  have hQ0 : ∀ p, 0 ≤ nsQ u b v p := fun p => by simp only [nsQ, overlap]; have := hb0 p.2; positivity
  have hF : Summable (fun p => hmean s (nsP a u v p) (nsQ u b v p)) :=
    Summable.of_nonneg_of_le (fun p => hmean_nonneg' s _ _ hs0 hs1 (hP0 p) (hQ0 p))
      (fun p => hmean_le_left s _ _ hs0 hs1 (hP0 p) (hQ0 p)) (hP.div_const _)
  have hpt : ∀ p, hmean s (nsP a u v p) (nsQ u b v p) ≤ GM p := fun p => by
    simp only [nsP, nsQ, overlap, hGMdef]
    exact hmean_le_gm s (a p.1) (b p.2) _ hs0 hs1 (ha0 p.1) (hb0 p.2) (by positivity)
  unfold classicalHM
  rw [← hGMsum]
  exact Summable.tsum_le_tsum hpt hF hGM

end T42

open QAlgorithms.Papers.Independent.Next46.P02 QChernoff.Trace
open MultiQHT

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hAtr : IsModulusTraceClass A)
    (hB : 0 ≤ B) (hBtr : IsModulusTraceClass B)
    {ι κ : Type*} (u : HilbertBasis ι ℂ H) (a : ι → ℝ) (hu : IsEigenbasis A u a)
    (v : HilbertBasis κ ℂ H) (b : κ → ℝ) (hv : IsEigenbasis B v b)
    (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    -- (65a)
    min s (1 - s) * classicalMinErr (nsP a u v) (nsQ u b v) ≤
        min s (1 - s) * classicalHM s (nsP a u v) (nsQ u b v) ∧
    -- (65b)
    min s (1 - s) * classicalHM s (nsP a u v) (nsQ u b v) ≤
        (basisOperatorTrace (opMin A B)).re ∧
    -- (65c)
    (basisOperatorTrace (opMin A B)).re ≤ classicalHM s (nsP a u v) (nsQ u b v) ∧
    -- (65d)
    classicalHM s (nsP a u v) (nsQ u b v) ≤
        1 / min s (1 - s) * classicalMinErr (nsP a u v) (nsQ u b v) ∧
    -- (65e)
    classicalHM s (nsP a u v) (nsQ u b v) ≤
        (basisOperatorTrace (qPow A (1 - s) * qPow B s)).re := by
  have hB1 := MultiQHT.proposition_B_1 A B hA hAtr hB hBtr u a hu v b hv s hs
  have ha0 : ∀ i, 0 ≤ a i := fun i => (T42.eig_nonneg' hA u a hu i).2
  have hb0 : ∀ j, 0 ≤ b j := fun j => (T42.eig_nonneg' hB v b hv j).2
  have hAfu : QCT.tauD u A ≠ ⊤ := by
    rw [← QCT.tauD_basis (referenceBasis (F := ℂ) (H := H)) u hA]
    exact QCT.tauD_ref_ne_top hA hAtr
  have hAs : Summable a :=
    (L46.summable_diag u hA hAfu).congr (fun i => (T42.eig_nonneg' hA u a hu i).1)
  exact ⟨hB1.1, hB1.2, T42.min_le_hm A B hA hAtr hB hBtr u a hu v b hv s hs.1 hs.2,
    T42.hm_le_minerr u v a b ha0 hb0 hAs s hs.1 hs.2,
    T42.hm_le_trpow A B hA hAtr hB hBtr u a hu v b hv s hs.1 hs.2⟩
