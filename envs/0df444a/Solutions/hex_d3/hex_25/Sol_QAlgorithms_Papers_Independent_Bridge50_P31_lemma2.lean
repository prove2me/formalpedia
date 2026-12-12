-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P31.lemma2
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:28:08.438155+00:00
-- url     : https://prove2.me/submissions/073f2f17-e541-4504-aa01-885e31c0c413

import Definitions.hex_ea.hex_a8.Def_QAlgorithms_Papers_Independent_Bridge50_P31

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Information100.P30 (MatrixMap)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)
open QAlgorithms.Papers.Independent.Dependency50.P21 (channelAdjoint)
open QAlgorithms.Papers.Independent.Dependency50.P28 (LE)
open QAlgorithms.Papers.Independent.Support50.P12
  (Alg AlgebraExtension PositiveOnConcreteAlgebra supp)
open QAlgorithms.Papers.Independent.Bridge50.P31 (supportCorner)

section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
private lemma trace_conjTranspose_mul_entries (X Y : Matrix I I ℂ) :
    (Xᴴ * Y).trace = ∑ p : I × I, conj (X p.1 p.2) * Y p.1 p.2 := by
  rw [Fintype.sum_prod_type' (fun i j => conj (X i j) * Y i j)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    starRingEnd_apply]
  exact Finset.sum_comm

omit [DecidableEq J] in
private lemma trace_channelAdjoint (T : MatrixMap I J) (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    ((T X)ᴴ * Y).trace = (Xᴴ * channelAdjoint T Y).trace := by
  have hX : (∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ)) = X := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact (Matrix.matrix_eq_sum_single X).symm
  have hTX (k l : J) : T X k l =
      ∑ p : I × I, X p.1 p.2 * T (Matrix.single p.1 p.2 1) k l := by
    conv_lhs => rw [← hX]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (Fintype.sum_prod_type' (fun i j => X i j * T (Matrix.single i j 1) k l)).symm
  have hAdjoint (i j : I) : channelAdjoint T Y i j =
      ∑ q : J × J, conj (T (Matrix.single i j 1) q.1 q.2) * Y q.1 q.2 := by
    exact (Fintype.sum_prod_type' (fun k l => conj (T (Matrix.single i j 1) k l) * Y k l)).symm
  simp_rw [trace_conjTranspose_mul_entries, hTX, hAdjoint, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private lemma trace_mul_nonneg_of_posSemidef {X Y : Matrix I I ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [Matrix.star_eq_conjTranspose, mul_assoc, Matrix.trace_mul_comm Cᴴ (C * Y)]
  exact (hY.mul_mul_conjTranspose_same C).trace_nonneg

private lemma trace_mul_mono {X Y Z : Mat I} (hX : X.PosSemidef) (hYZ : Y ≤ Z) :
    (X * Y).trace ≤ (X * Z).trace := by
  have h := trace_mul_nonneg_of_posSemidef hX (Matrix.le_iff.mp hYZ)
  rwa [mul_sub, trace_sub, sub_nonneg] at h

private lemma mul_eq_zero_of_trace_mul_eq_zero {X Y : Mat I} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) (h : (X * Y).trace = 0) : X * Y = 0 := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  obtain ⟨D, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  simp only [Matrix.star_eq_conjTranspose] at h ⊢
  have hz : C * Dᴴ = 0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      ((C * Dᴴ) * (D * Cᴴ)).trace = (Cᴴ * ((C * Dᴴ) * D)).trace := by
        rw [← mul_assoc (C * Dᴴ) D Cᴴ, Matrix.trace_mul_comm]
      _ = 0 := by simpa only [mul_assoc] using h
  calc
    (Cᴴ * C) * (Dᴴ * D) = Cᴴ * (C * Dᴴ) * D := by noncomm_ring
    _ = 0 := by rw [hz, mul_zero, zero_mul]

-- Positive and negative parts of elements of a concrete star subalgebra stay in it.
private lemma map_eq_zero_of_posSemidef {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Alg I) (F : Mat I →ₗ[ℂ] V)
    (hF : ∀ X ∈ A, X.PosSemidef → F X = 0) {X : Mat I} (hX : X ∈ A) : F X = 0 := by
  let : IsClosed (A : Set (Mat I)) := A.toSubmodule.closed_of_finiteDimensional
  have h_self (Y : Mat I) (hYA : Y ∈ A) (hY : IsSelfAdjoint Y) : F Y = 0 := by
    have hplus : Y⁺ ∈ A := cfcₙ_mem (𝕜' := ℂ) (·⁺ : ℝ → ℝ) hYA
    have hminus : Y⁻ ∈ A := cfcₙ_mem (𝕜' := ℂ) (·⁻ : ℝ → ℝ) hYA
    rw [← CFC.posPart_sub_negPart Y hY, map_sub,
      hF _ hplus (CFC.posPart_nonneg Y).posSemidef,
      hF _ hminus (CFC.negPart_nonneg Y).posSemidef, sub_zero]
  have hreal : (realPart X : Mat I) ∈ A := by
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact A.smul_mem (A.add_mem hX (A.star_mem' hX)) _
  have himag : (imaginaryPart X : Mat I) ∈ A := by
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact A.smul_mem (A.smul_mem (A.sub_mem hX (A.star_mem' hX)) _) _
  rw [← realPart_add_I_smul_imaginaryPart X, map_add, map_smul,
    h_self _ hreal (realPart X).property, h_self _ himag (imaginaryPart X).property,
    smul_zero, add_zero]

private lemma posSemidef_of_trace_test (A : Alg I) {Y : Mat I} (hY : Y ∈ A)
    (htrace : ∀ X ∈ A, X.PosSemidef → 0 ≤ (X * Y).trace) : Y.PosSemidef := by
  let D := Y - Yᴴ
  let F : Mat I →ₗ[ℂ] ℂ := (Matrix.traceLinearMap I ℂ ℂ).comp (LinearMap.mulRight ℂ D)
  have hF : ∀ X ∈ A, X.PosSemidef → F X = 0 := by
    intro X hXA hX
    change (X * (Y - Yᴴ)).trace = 0
    have hconj : (X * Yᴴ).trace = conj (X * Y).trace := by
      change _ = star (X * Y).trace
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        hX.isHermitian.eq, Matrix.trace_mul_comm]
    rw [mul_sub, trace_sub, hconj, Complex.conj_eq_iff_im.mpr
      (Complex.nonneg_iff.mp (htrace X hXA hX)).2.symm, sub_self]
  have hD : D ∈ A := A.sub_mem hY (A.star_mem' hY)
  have hzero : (Dᴴ * D).trace = 0 := map_eq_zero_of_posSemidef A F hF (A.star_mem' hD)
  have hHerm : Y.IsHermitian := (sub_eq_zero.mp
      (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hzero)).symm
  let : IsClosed (A : Set (Mat I)) := A.toSubmodule.closed_of_finiteDimensional
  have hneg : Y⁻ ∈ A := cfcₙ_mem (𝕜' := ℂ) (·⁻ : ℝ → ℝ) hY
  have hps : Y⁻.PosSemidef := (CFC.negPart_nonneg Y).posSemidef
  have hprod : Y⁻ * Y = -(Y⁻ * Y⁻) := calc
    Y⁻ * Y = Y⁻ * (Y⁺ - Y⁻) := congrArg (Y⁻ * ·) (CFC.posPart_sub_negPart Y hHerm.isSelfAdjoint).symm
    _ = _ := by rw [mul_sub, CFC.negPart_mul_posPart, zero_sub]
  have h := htrace _ hneg hps
  rw [hprod, trace_neg, neg_nonneg] at h
  have hnegZero : Y⁻ = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [hps.isHermitian.eq]
    exact le_antisymm h (trace_mul_nonneg_of_posSemidef hps hps)
  have hp := CFC.posPart_nonneg Y
  rw [← CFC.posPart_sub_negPart Y hHerm.isSelfAdjoint, hnegZero, sub_zero]
  exact hp.posSemidef

private lemma channelAdjoint_posSemidef (A : Alg I) (T : MatrixMap I J)
    (hmap : ∀ Y, channelAdjoint T Y ∈ A) (hpos : PositiveOnConcreteAlgebra A T)
    {Y : Mat J} (hY : Y.PosSemidef) : (channelAdjoint T Y).PosSemidef := by
  apply posSemidef_of_trace_test A (hmap Y)
  intro X hXA hX
  have hTX := hpos X hXA hX
  rw [← hX.isHermitian.eq, ← trace_channelAdjoint T, hTX.isHermitian.eq]
  exact trace_mul_nonneg_of_posSemidef hTX hY

omit [DecidableEq J] in
private lemma channelAdjoint_sub (T : MatrixMap I J) (X Y : Mat J) :
    channelAdjoint T (X - Y) = channelAdjoint T X - channelAdjoint T Y := by
  ext i j
  simp [channelAdjoint, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma supp_eq_cfc (X : Mat I) :
    supp X = cfc (fun t : ℝ => if t = 0 then 0 else 1) X := by
  simp [supp, supportPower]

private lemma supp_mem (A : Alg I) {X : Mat I} (hX : X ∈ A) : supp X ∈ A := by
  let : IsClosed (A : Set (Mat I)) := A.toSubmodule.closed_of_finiteDimensional
  rw [supp_eq_cfc]
  exact cfc_mem (𝕜' := ℂ) _ hX

private lemma supp_properties {X : Mat I} (hX : X.PosSemidef) :
    (supp X).PosSemidef ∧ supp X ≤ 1 ∧ supp X * supp X = supp X := by
  let f : ℝ → ℝ := fun t => if t = 0 then 0 else 1
  have hf : ContinuousOn f (spectrum ℝ X) := X.finite_real_spectrum.continuousOn f
  rw [supp_eq_cfc]
  change (cfc f X).PosSemidef ∧ cfc f X ≤ 1 ∧ cfc f X * cfc f X = cfc f X
  refine ⟨(cfc_nonneg (fun t _ => by dsimp [f]; split <;> norm_num)).posSemidef, ?_, ?_⟩
  · rw [← map_one (algebraMap ℝ (Mat I))]
    exact (cfc_le_algebraMap_iff f 1 X hf hX.isHermitian.isSelfAdjoint).mpr
      fun t _ => by dsimp [f]; split <;> norm_num
  · rw [← cfc_mul f f X hf hf]
    exact cfc_congr fun t _ => by dsimp [f]; split <;> norm_num

private lemma mul_compl_supp_eq_zero {X : Mat I} (hX : X.PosSemidef) : X * (1 - supp X) = 0 := by
  let f : ℝ → ℝ := fun t => if t = 0 then 0 else 1
  have hf : ContinuousOn f (spectrum ℝ X) := X.finite_real_spectrum.continuousOn f
  have hId := cfc_id' ℝ X hX.isHermitian.isSelfAdjoint
  have hmul : X * supp X = X := by
    rw [supp_eq_cfc]
    change X * cfc f X = X
    calc
      X * cfc f X = cfc (fun t => t * f t) X := by
        rw [cfc_mul (fun t : ℝ => t) f X continuous_id.continuousOn hf, hId]
      _ = X := (cfc_congr fun t _ => by by_cases ht : t = 0 <;> simp [f, ht]).trans hId
  rw [mul_sub, mul_one, hmul, sub_self]

private lemma supp_mul_eq_zero {X Y : Mat I} (hX : X.PosSemidef) (hXY : X * Y = 0) :
    supp X * Y = 0 := by
  let g : ℝ → ℝ := fun t => t⁻¹
  have hg : ContinuousOn g (spectrum ℝ X) := X.finite_real_spectrum.continuousOn g
  have heq : cfc g X * X = supp X := by
    rw [supp_eq_cfc]
    calc
      cfc g X * X = cfc (fun t => g t * t) X := by
        rw [cfc_mul g (fun t : ℝ => t) X hg continuous_id.continuousOn,
          cfc_id' ℝ X hX.isHermitian.isSelfAdjoint]
      _ = _ := cfc_congr fun t _ => by by_cases ht : t = 0 <;> simp [g, ht]
  rw [← heq, mul_assoc, hXY, mul_zero]

private lemma trace_mul_eq_zero_of_le {X Y Z : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hle : Y ≤ Z) (hXZ : X * Z = 0) : (X * Y).trace = 0 := by
  have h := trace_mul_mono hX hle
  rw [hXZ, trace_zero] at h
  exact le_antisymm h (trace_mul_nonneg_of_posSemidef hX hY)

-- A positive contraction has zero trace pairing with X exactly when it lies
-- below the complementary support projection of X.
private lemma le_compl_supp_iff {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hle : Y ≤ 1) : Y ≤ 1 - supp X ↔ (X * Y).trace = 0 := by
  refine ⟨fun h => trace_mul_eq_zero_of_le hX hY h (mul_compl_supp_eq_zero hX), ?_⟩
  intro h
  obtain ⟨hP, _, hPP⟩ := supp_properties hX
  let P := supp X
  let Q : Mat I := 1 - P
  have hann : P * Y = 0 := supp_mul_eq_zero hX (mul_eq_zero_of_trace_mul_eq_zero hX hY h)
  have hPstar : Pᴴ = P := hP.isHermitian.eq
  have hann' : Y * P = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_zero, hPstar, hY.isHermitian.eq]
      using congrArg Matrix.conjTranspose hann
  have hQ : Qᴴ = Q := by simp [Q, P, hP.isHermitian.eq]
  have hQQ : Q * Q = Q := by
    change (1 - P) * (1 - P) = 1 - P
    rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  have hQY : Q * Y = Y := by simp [Q, sub_mul, hann]
  have hYQ : Y * Q = Y := by simp [Q, mul_sub, hann']
  apply Matrix.le_iff.mpr
  change (Q - Y).PosSemidef
  simpa only [hQ, mul_sub, mul_one, sub_mul, hQQ, hQY, hYQ] using
    (Matrix.le_iff.mp hle).mul_mul_conjTranspose_same Q

end

theorem solution {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J] (A : Alg I) (B : Alg J) (T : MatrixMap I J)
    (hmap : AlgebraExtension A B T) (hpos : PositiveOnConcreteAlgebra A T)
    (hsub : LE (channelAdjoint T 1) 1)
    (rho sigma : Mat I) (hrho : rho ∈ A) (hrhop : rho.PosSemidef)
    (hsigma : sigma ∈ A) (hsigmap : sigma.PosSemidef) :
    let p := supp rho
    let p0 := supp (T rho)
    LE (channelAdjoint T (1 - p0)) (1 - p) ∧
    (LE (supp sigma) p → LE (supp (T sigma)) p0) ∧
    (∀ a ∈ supportCorner A p, T a ∈ supportCorner B p0) ∧
    (channelAdjoint T 1 = 1 → LE p (channelAdjoint T p0)) := by
  dsimp only
  let p := supp rho
  let p0 := supp (T rho)
  let D := channelAdjoint T (1 - p0)
  have hTrho := hpos rho hrho hrhop
  obtain ⟨hp, _, hpp⟩ := supp_properties hrhop
  obtain ⟨hp0, hp0le, _⟩ := supp_properties hTrho
  have hcompl : (1 - p0).PosSemidef := Matrix.le_iff.mp hp0le
  have hcomplLe : 1 - p0 ≤ 1 := sub_le_self _ hp0.nonneg
  have hD : D.PosSemidef := channelAdjoint_posSemidef A T hmap.2 hpos hcompl
  have hSub : channelAdjoint T 1 ≤ 1 := Matrix.le_iff.mpr hsub
  have hsubD : D ≤ 1 := by
    have hAdjp := channelAdjoint_posSemidef A T hmap.2 hpos hp0
    rw [show D = channelAdjoint T 1 - channelAdjoint T p0 from channelAdjoint_sub T 1 p0]
    exact (sub_le_self _ hAdjp.nonneg).trans hSub
  have trace_adjoint (X : Mat I) (hXA : X ∈ A) (hX : X.PosSemidef) :
      (X * D).trace = (T X * (1 - p0)).trace := by
    calc
      (X * D).trace = (Xᴴ * D).trace := by rw [hX.isHermitian.eq]
      _ = _ := by rw [← trace_channelAdjoint T, (hpos X hXA hX).isHermitian.eq]
  have hfirst : D ≤ 1 - p := (le_compl_supp_iff hrhop hD hsubD).mpr <| by
    rw [trace_adjoint rho hrho hrhop, mul_compl_supp_eq_zero hTrho, trace_zero]
  refine ⟨Matrix.le_iff.mp hfirst, ?_, ?_, ?_⟩
  · intro h
    have hh : supp sigma ≤ p := Matrix.le_iff.mpr h
    have hz := (le_compl_supp_iff hsigmap hD hsubD).mp
      (hfirst.trans (sub_le_sub_left hh 1))
    rw [trace_adjoint sigma hsigma hsigmap] at hz
    have hc := (le_compl_supp_iff (hpos sigma hsigma hsigmap) hcompl hcomplLe).mpr hz
    exact Matrix.le_iff.mp ((sub_le_sub_iff_left 1).mp hc)
  · -- First establish the compression identity on positive compressions of members of A.
    let compress := LinearMap.mulLeftRight ℂ (p, p)
    let targetCompress := LinearMap.mulLeftRight ℂ (p0, p0)
    let F := targetCompress.comp (T.comp compress) - T.comp compress
    have hpA : p ∈ A := supp_mem A hrho
    have hF : ∀ X ∈ A, X.PosSemidef → F X = 0 := by
      intro X hXA hX
      let a := p * X * p
      have haA : a ∈ A := A.mul_mem (A.mul_mem hpA hXA) hpA
      have ha : a.PosSemidef := by
        have hpstar : pᴴ = p := hp.isHermitian.eq
        simpa only [a, hpstar] using hX.mul_mul_conjTranspose_same p
      have hAnn : a * (1 - p) = 0 := by
        dsimp only [a]
        rw [mul_assoc (p * X), mul_sub, mul_one, hpp, sub_self, mul_zero]
      have hz := trace_mul_eq_zero_of_le ha hD hfirst hAnn
      rw [trace_adjoint a haA ha] at hz
      have hTa := hpos a haA ha
      have hRight : T a * (1 - p0) = 0 := mul_eq_zero_of_trace_mul_eq_zero hTa hcompl hz
      have hLeft : (1 - p0) * T a = 0 := by
        simpa only [conjTranspose_mul, conjTranspose_zero, hTa.isHermitian.eq, hcompl.isHermitian.eq]
          using congrArg Matrix.conjTranspose hRight
      rw [mul_sub, mul_one, sub_eq_zero] at hRight
      rw [sub_mul, one_mul, sub_eq_zero] at hLeft
      change p0 * T a * p0 - T a = 0
      exact sub_eq_zero.mpr ((congrArg (· * p0) hLeft.symm).trans hRight.symm)
    intro a ha
    change a ∈ A ∧ p * a * p = a at ha
    refine ⟨hmap.1 a, ?_⟩
    have h := map_eq_zero_of_posSemidef A F hF ha.1
    change p0 * T (p * a * p) * p0 - T (p * a * p) = 0 at h
    simpa only [ha.2, sub_eq_zero] using h
  · intro hu
    rw [show D = channelAdjoint T 1 - channelAdjoint T p0 from channelAdjoint_sub T 1 p0,
      hu] at hfirst
    exact Matrix.le_iff.mp ((sub_le_sub_iff_left 1).mp hfirst)
