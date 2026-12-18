-- Prove2me | solution 1 for MultiQHT.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:02:13.161701+00:00
-- url     : https://prove2.me/submissions/55493c99-4ec8-4987-aa0c-ec966d7bb334

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators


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

/-- The Audenaert chain in the positive trace: `tau A <= tau(A^{s/2} B^t A^{s/2}) + tau P`
whenever `A <= B + P`, all positive, `tau B` finite, `s, t > 0`, `s + t = 1`. -/
theorem chain {ι : Type*} (b : HilbertBasis ι ℂ H) {A B P : H →L[ℂ] H} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hABP : A ≤ B + P) (hBfin : tauD b B ≠ ⊤)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    tauD b A ≤ tauD b (A ^ (s / 2) * B ^ t * A ^ (s / 2)) + tauD b P := by
  set D := B + P with hDdef
  have hD : 0 ≤ D := add_nonneg hB hP
  have hBD : B ≤ D := le_add_of_nonneg_right hP
  have hBt : B ^ t ≤ D ^ t := CFC.rpow_le_rpow ⟨ht.le, by linarith⟩ hBD
  have hAs : A ^ s ≤ D ^ s := CFC.rpow_le_rpow ⟨hs.le, by linarith⟩ hABP
  have hAt : A ^ t ≤ D ^ t := CFC.rpow_le_rpow ⟨ht.le, by linarith⟩ hABP
  have hBs : B ^ s ≤ D ^ s := CFC.rpow_le_rpow ⟨hs.le, by linarith⟩ hBD
  set E := D ^ t - B ^ t with hEdef
  have hE : 0 ≤ E := sub_nonneg.mpr hBt
  set a := A ^ (s / 2)
  set d := D ^ (s / 2)
  set g := B ^ (t / 2)
  set e := CFC.sqrt E
  have ha : IsSelfAdjoint a := CFC.rpow_nonneg.isSelfAdjoint
  have hd : IsSelfAdjoint d := CFC.rpow_nonneg.isSelfAdjoint
  have hg : IsSelfAdjoint g := CFC.rpow_nonneg.isSelfAdjoint
  have he : IsSelfAdjoint e := (CFC.sqrt_nonneg E).isSelfAdjoint
  have hee : e * e = E := CFC.sqrt_mul_sqrt_self E hE
  have hBt0 : 0 ≤ B ^ t := CFC.rpow_nonneg
  have hDt0 : 0 ≤ D ^ t := CFC.rpow_nonneg
  -- step 1-2
  have s1 : tauD b A ≤ tauD b (a * B ^ t * a) + tauD b (a * E * a) := by
    have hA1 := rpow_sandwich hA hs ht hst
    have hle : A ≤ a * B ^ t * a + a * E * a := by
      calc A = a * A ^ t * a := hA1
        _ ≤ a * D ^ t * a := conj_le' ha hAt
        _ = a * B ^ t * a + a * E * a := by
          rw [hEdef]; noncomm_ring
    calc tauD b A ≤ tauD b (a * B ^ t * a + a * E * a) := tauD_mono b hle
      _ = _ := tauD_add b (conj_nonneg' ha hBt0) (conj_nonneg' ha hE)
  -- step 3-4
  have s2 : tauD b (a * E * a) ≤ tauD b (d * E * d) := by
    calc tauD b (a * E * a) = tauD b (a * (e * e) * a) := by rw [hee]
      _ = tauD b (e * (a * a) * e) := tauD_conj_swap b ha he
      _ = tauD b (e * A ^ s * e) := by rw [← rpow_half_sq hs]
      _ ≤ tauD b (e * D ^ s * e) := tauD_mono b (conj_le' he hAs)
      _ = tauD b (e * (d * d) * e) := by rw [← rpow_half_sq hs]
      _ = tauD b (d * (e * e) * d) := (tauD_conj_swap b hd he).symm
      _ = tauD b (d * E * d) := by rw [hee]
  -- step 5-7
  have s3 : tauD b (d * E * d) ≤ tauD b P := by
    have hD1 : D = d * B ^ t * d + d * E * d := by
      calc D = d * D ^ t * d := rpow_sandwich hD hs ht hst
        _ = _ := by rw [hEdef]; noncomm_ring
    have hsum : tauD b D = tauD b (d * B ^ t * d) + tauD b (d * E * d) := by
      conv_lhs => rw [hD1]
      exact tauD_add b (conj_nonneg' hd hBt0) (conj_nonneg' hd hE)
    have hBle : tauD b B ≤ tauD b (d * B ^ t * d) := by
      have hB1 : B = g * B ^ s * g := by
        have := rpow_sandwich hB ht hs (by linarith)
        exact this
      calc tauD b B = tauD b (g * B ^ s * g) := by rw [← hB1]
        _ ≤ tauD b (g * D ^ s * g) := tauD_mono b (conj_le' hg hBs)
        _ = tauD b (g * (d * d) * g) := by rw [← rpow_half_sq hs]
        _ = tauD b (d * (g * g) * d) := (tauD_conj_swap b hd hg).symm
        _ = tauD b (d * B ^ t * d) := by rw [← rpow_half_sq ht]
    have hDsplit : tauD b D = tauD b B + tauD b P := tauD_add b hB hP
    have : tauD b B + tauD b (d * E * d) ≤ tauD b B + tauD b P := by
      rw [← hDsplit, hsum]; gcongr
    exact (ENNReal.add_le_add_iff_left hBfin).mp this
  calc tauD b A ≤ tauD b (a * B ^ t * a) + tauD b (a * E * a) := s1
    _ ≤ tauD b (a * B ^ t * a) + tauD b P := by gcongr; exact s2.trans s3


/-! Stage 3: the platform definitions (modulus of a positive operator, trace class => finite tau). -/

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


open QAlgorithms.Papers.Independent.Next46.P02 Filter
open scoped Topology
open MultiQHT

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A B : H →L[ℂ] H) (hA : 0 ≤ A) (hAtr : IsModulusTraceClass A)
    (hB : 0 ≤ B) (hBtr : IsModulusTraceClass B) :
    Tendsto (fun ε : ℝ => basisOperatorTrace (A * Ring.inverse (opMax A B + (ε : ℂ) • 1) * B))
      (𝓝[>] 0) (𝓝 (basisOperatorTrace (opMin A B))) :=
  L46.main46 A B hA hAtr hB hBtr
