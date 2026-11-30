-- Prove2me | solution 1 for Auto.aux_char_translation_integral_norm_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:13:11.69314+00:00
-- url     : https://prove2.me/submissions/683e36fa-e505-45df-9bc3-6c9e2376b48b

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution {f : ℝ → ℝ}
    (hf : Integrable f) :
    Continuous (fun p : ℝ => ∫ x : ℝ, ‖f (x - p) - f x‖) := by
  let Traw : C(ℝ × ℝ, ℝ) :=
    ⟨fun z => z.2 - z.1, by fun_prop⟩
  let T : ℝ → C(ℝ, ℝ) := fun p => Traw.curry p
  have hT : Continuous T := Traw.curry.continuous
  let hmem : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
  let u : Lp ℝ 1 volume := hmem.toLp
  let F : ℝ → Lp ℝ 1 volume := fun p =>
    Lp.compMeasurePreserving (T p) (measurePreserving_sub_right volume p) u
  have hF : Continuous F := by
    exact continuous_const.compMeasurePreservingLp hT
      (fun p => measurePreserving_sub_right volume p) (by simp)
  have hFnorm (p : ℝ) : ‖F p - u‖ = ∫ x : ℝ, ‖f (x - p) - f x‖ := by
    have hcomp : ((F p - u : Lp ℝ 1 volume) : ℝ → ℝ) =ᵐ[volume]
        fun x => f (x - p) - f x := by
      filter_upwards [Lp.coeFn_sub (F p) u,
        Lp.coeFn_compMeasurePreserving u (measurePreserving_sub_right volume p),
        hmem.coeFn_toLp.comp_tendsto
          (Measure.QuasiMeasurePreserving.tendsto_ae
            (measurePreserving_sub_right volume p).quasiMeasurePreserving),
        hmem.coeFn_toLp] with x hsub hF hshift hu
      rw [hsub]
      change ((Lp.compMeasurePreserving (fun x : ℝ => x - p)
        (measurePreserving_sub_right volume p) u : Lp ℝ 1 volume) : ℝ → ℝ) x - u x = _
      rw [hF]
      simpa only [Function.comp_apply] using congrArg₂ (· - ·) hshift hu
    have hdiff : Integrable (fun x : ℝ => f (x - p) - f x) :=
      (hf.comp_sub_right p).sub hf
    rw [Lp.norm_def, eLpNorm_congr_ae hcomp, eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm hdiff,
      ENNReal.toReal_ofReal (integral_nonneg fun x => norm_nonneg _)]
  have hFu : Continuous fun p => ‖F p - u‖ := (hF.sub continuous_const).norm
  simpa only [hFnorm] using hFu
end Auto
