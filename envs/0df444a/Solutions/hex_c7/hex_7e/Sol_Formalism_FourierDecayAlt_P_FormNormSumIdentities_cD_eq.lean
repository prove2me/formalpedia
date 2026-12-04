-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.cD_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:33:20.244268+00:00
-- url     : https://prove2.me/submissions/60567eb1-6e35-4aee-a4f0-79ec4c18e4a1

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
import Theorems.hex_35.hex_1a.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_fs_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.FormNormSumIdentities
theorem _root_.solution (r : ℕ) {g : ℝ} (b s : ℕ) (hs : 2 ≤ s) (x D : ℂ) (hx : x ≠ 0) :
    GermFibreKernels.fs r g (b + s - 1) 1 (x ^ (s - 1) * D) * GermFibreKernels.fs r g b (s - 1) x⁻¹ ^ (s - 1) = kapD r g b s * D := by
  unfold kapD
  rw [fs_eq r g (b + s - 1) 1, fs_eq r g b (s - 1) x⁻¹, mul_pow, inv_pow]
  field_simp
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
