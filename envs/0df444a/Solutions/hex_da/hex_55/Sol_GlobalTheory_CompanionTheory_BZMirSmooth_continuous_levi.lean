-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZMirSmooth.continuous_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:18:28.298642+00:00
-- url     : https://prove2.me/submissions/4d420515-dd44-4e2f-9325-675471dad845

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_cb.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsSmoothTwAct
import Definitions.hex_61.hex_2d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_VectorStabilizer
import Definitions.hex_3c.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinus
import Theorems.hex_52.hex_93.Thm_GlobalTheory_CompanionTheory_BZMirSmooth_continuous_glEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirSmooth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZMirSmooth
theorem _root_.solution (n : ℕ) : Continuous (levi k n) :=
  (continuous_glEmb n).subtype_mk _
end GlobalTheory.CompanionTheory.BZMirSmooth
