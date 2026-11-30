-- Prove2me | solution 1 for Auto.aux_aToLambda_explicit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:42.599201+00:00
-- url     : https://prove2.me/submissions/34a1c6ba-ddd6-4f96-b172-46bde1303bb3

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_b7.hex_1d.Thm_Auto_aux_aToLambda_eLpNorm_two_sq_eq_ofReal_integral_sq
public import Theorems.hex_9c.hex_57.Thm_Auto_aux_aToLambda_rawTwistedAverage_sq_fubini
public import Theorems.hex_f8.hex_d9.Thm_Auto_aux_aToLambda_twistedAverage_toLp_eq_rawTwistedAverage
public import Theorems.hex_4f.hex_dc.Thm_Auto_aux_aToLambda_rawTwistedSquareIntegrand_integral_eq_prismForm
public import Theorems.hex_2f.hex_b6.Thm_Auto_aux_aToLambda_toLp_integral_comp

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open aux_aToLambda
namespace Auto
theorem _root_.solution {d : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    eLpNorm (twistedAverage phi (fun i x ↦ f i x)) 2 volume ^ 2 =
      ENNReal.ofReal
        (prismForm (d + 1) 1 (by omega) (by omega)
          (fun y ↦ phi (y.1 0) * phi (y.2 0))
          (fun i x ↦ transformedFunctions f i x)) := by
  have hRaw := rawTwistedAverage_sq_fubini phi f
  have hT2 : Integrable (fun z : EuclideanSpace ℝ (Fin (d + 1)) =>
      twistedAverage phi (fun i x => f i x) z ^ 2) := by
    have hcomp :=
      (PiLp.volume_preserving_ofLp (Fin (d + 1))).integrable_comp_of_integrable hRaw.1
    refine hcomp.congr ?_
    filter_upwards [] with z
    change rawTwistedAverage phi f z.ofLp ^ 2 =
      twistedAverage phi (fun i x => f i x) z ^ 2
    rw [← twistedAverage_toLp_eq_rawTwistedAverage phi f z.ofLp,
      WithLp.toLp_ofLp]
  have hTInt :
      (∫ z : EuclideanSpace ℝ (Fin (d + 1)),
        twistedAverage phi (fun i x => f i x) z ^ 2) =
        ∫ x : RealVector (d + 1), rawTwistedAverage phi f x ^ 2 := by
      calc
        (∫ z : EuclideanSpace ℝ (Fin (d + 1)),
            twistedAverage phi (fun i x => f i x) z ^ 2) =
            ∫ x : RealVector (d + 1),
              twistedAverage phi (fun i z => f i z) (WithLp.toLp 2 x) ^ 2 :=
          (toLp_integral_comp (fun z : EuclideanSpace ℝ (Fin (d + 1)) =>
            twistedAverage phi (fun i x => f i x) z ^ 2) hT2).symm
        _ = ∫ x : RealVector (d + 1), rawTwistedAverage phi f x ^ 2 := by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [twistedAverage_toLp_eq_rawTwistedAverage phi f x]
  calc
    eLpNorm (twistedAverage phi (fun i x => f i x)) 2 volume ^ 2 =
        ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin (d + 1)),
          twistedAverage phi (fun i x => f i x) z ^ 2) :=
      eLpNorm_two_sq_eq_ofReal_integral_sq volume _ hT2
    _ = ENNReal.ofReal (∫ x : RealVector (d + 1), rawTwistedAverage phi f x ^ 2) := by
      rw [hTInt]
    _ = ENNReal.ofReal (∫ q, rawTwistedSquareIntegrand phi f q) := by
      rw [hRaw.2]
    _ = ENNReal.ofReal
        (prismForm (d + 1) 1 (by omega) (by omega)
          (fun y => phi (y.1 0) * phi (y.2 0))
          (fun i x => transformedFunctions f i x)) := by
      rw [rawTwistedSquareIntegrand_integral_eq_prismForm phi f]
end Auto
