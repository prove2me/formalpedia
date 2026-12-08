-- Prove2me | solution 1 for GlobalTheory.ThetaTransform.RealSchwartz.continuous_embR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:20:57.071057+00:00
-- url     : https://prove2.me/submissions/7d6e4a35-b8b0-48c8-accd-2347bd1883ee

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_67.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DerivativeClosedFunctionClassSmoothAndSchwartz
import Definitions.hex_e5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzInverseThetaTransformOnRealTranslates
import Theorems.hex_34.hex_97.Thm_GlobalTheory_ThetaTransform_RealSchwartz_continuous_mixedSpace_symm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaTransform GlobalTheory.ThetaTransform.RealSchwartz
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ThetaTransform.RealSchwartz
theorem _root_.solution {N : ℕ} : Continuous (embR : (Fin N → mixedEmbedding.mixedSpace F) → Fin N → AF F) := by
  apply continuous_pi
  intro i
  show Continuous fun t : Fin N → mixedEmbedding.mixedSpace F =>
    (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (t i), 0) : InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)
  exact (continuous_mixedSpace_symm.comp (continuous_apply i)).prodMk continuous_const
end GlobalTheory.ThetaTransform.RealSchwartz
