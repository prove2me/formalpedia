-- Prove2me | solution 1 for GlobalTheory.Published.siegelEisensteinContinuation_of_doublingMethod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:46.813971+00:00
-- url     : https://prove2.me/submissions/59e83f3e-ff29-4525-87c4-7570356ad649

import Mathlib
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Eis
namespace GlobalTheory.Published
theorem _root_.solution (h : DoublingMethod) : SiegelEisensteinContinuation :=
  fun D V h0 a ha hI μ b hμ hb s₁ φ hφ => (h D V h0 a ha hI μ b hμ hb s₁ φ hφ).1
end GlobalTheory.Published
