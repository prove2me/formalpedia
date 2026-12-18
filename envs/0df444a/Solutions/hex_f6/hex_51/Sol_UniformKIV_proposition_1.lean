-- Prove2me | solution 1 for UniformKIV.proposition_1
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:41:09.50878+00:00
-- url     : https://prove2.me/submissions/e9dcb67c-3127-41a4-9041-90ba8970ff92

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory
open UniformKIV

private noncomputable def model : KIVModel Bool Bool ℝ ℝ where
  ψ := fun _ => 1
  ϕ := fun z => if z then 1 else 0
  P := Measure.dirac (false,false,1)
  h0 := 1

private lemma dense_span_one {s : Set ℝ} (h : 1 ∈ s) :
    Dense (Submodule.span ℝ s : Set ℝ) := by
  have hone := Submodule.subset_span h (R := ℝ)
  have ht : Submodule.span ℝ s = ⊤ := by
    apply top_unique
    intro x _
    simpa using (Submodule.span ℝ s).smul_mem x hone
  simp [ht]

private lemma standing_model : Standing model 1 1 1 := by
  refine ⟨inferInstanceAs (IsProbabilityMeasure (Measure.dirac _)),measurable_const,
    Measurable.of_discrete,by norm_num,by norm_num,by norm_num,fun _ => by simp [model],
    ?_,dense_span_one ⟨false,rfl⟩,dense_span_one ⟨true,rfl⟩,?_,?_⟩
  · intro z; cases z <;> simp [model]
  · simp [model,resid,Real.inner_apply]
  · have he : resid model =ᵐ[model.P] (0 : Bool × Bool × ℝ → ℝ) := by
      simp [Filter.EventuallyEq,model,resid,Real.inner_apply]
    filter_upwards [condExp_congr_ae (m := zSigma) he] with x hx
    simpa using hx

private lemma s_model : S model = 0 := by
  simp [S,model,outer]

private lemma t_model : T model = 1 := by
  have hle : (zSigma (𝒵 := Bool) (𝒳 := Bool)) ≤ (inferInstance : MeasurableSpace (Bool × Bool × ℝ)) := measurable_fst.comap_le
  have hC : cme model = fun _ => (1:ℝ) := by
    letI : IsProbabilityMeasure model.P := inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))
    exact condExp_const hle _
  unfold T
  rw [hC]
  ext
  simp [model,outer,Real.inner_apply]

private lemma pow_zero_id (x : ℝ) : rpowApply (1 : ℝ →L[ℝ] ℝ) 0 x = x := by
  obtain ⟨s,b,-⟩ := exists_hilbertBasis ℝ ℝ
  have he : ∃ (s : Set ℝ) (b : HilbertBasis s ℝ ℝ), ∀ i : s,
      (1 : ℝ →L[ℝ] ℝ) (b i) = ⟪b i, (1 : ℝ →L[ℝ] ℝ) (b i)⟫_ℝ • b i := by
    refine ⟨s,b,fun i => ?_⟩
    simp [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one]
  unfold rpowApply
  rw [dif_pos he]
  simpa only [Real.rpow_zero,one_mul,HilbertBasis.repr_apply_apply] using
    (he.choose_spec.choose.hasSum_repr x).tsum_eq

theorem solution : ¬ (∀ {𝒵 𝒳 Hx Hz : Type} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (μ lam : ℝ) (hμ : 0 < μ) (hμlam : μ ≤ lam) (hlam1 : lam ≤ 1)
    (hreg : μ ^ β * r < lam ^ ((1 : ℝ) / 2)) (n : ℕ),
    Real.sqrt n * ‖hml M μ lam - M.h0‖ ≤
        Real.sqrt n * ‖h0l M lam - M.h0‖ / (1 - specConst β * r * μ ^ β / lam ^ ((1 : ℝ) / 2)) ∧
      Real.sqrt n * ‖h0l M lam - M.h0‖ / (1 - specConst β * r * μ ^ β / lam ^ ((1 : ℝ) / 2)) ≤
        Real.sqrt n * (specConst α * lam ^ α * ‖w0‖) /
          (1 - specConst β * r * μ ^ β / lam ^ ((1 : ℝ) / 2))) := by
  intro h
  have src : SourceCond model 0 1 := ⟨le_rfl,by norm_num,by rw [t_model,pow_zero_id]; rfl⟩
  have link : LinkCond model 1 0 := by
    refine ⟨by norm_num,le_rfl,le_rfl,?_⟩
    intro x g
    simp [s_model]
  have bad := (h model 1 1 1 standing_model 0 1 src 1 0 link 1 1 (by norm_num) le_rfl
    le_rfl (by norm_num) 1).1
  have hh : hml model 1 1 = 0 := by simp [hml,Tmu,s_model]
  have hr : h0l model 1 = 1/2 := by
    unfold h0l
    rw [t_model]
    have hi : (1 : ℝ →L[ℝ] ℝ) + (1:ℝ) • 1 = (2:ℝ) • 1 := by module
    rw [hi]
    let A : ℝ →L[ℝ] ℝ := (2:ℝ) • 1
    have hu : IsUnit A := (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)).map (algebraMap ℝ (ℝ →L[ℝ] ℝ))
    have h := congrArg (fun F : ℝ →L[ℝ] ℝ => F (1:ℝ)) (Ring.mul_inverse_cancel A hu)
    change 2 * (Ring.inverse A (1:ℝ)) = 1 at h
    change Ring.inverse A (1:ℝ) = _
    linarith
  rw [hh,hr] at bad
  norm_num [model] at bad
