-- Prove2me | solution 1 for Formalism.L2.S.Pv.ClassCounting.aaS_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:41:14.6235+00:00
-- url     : https://prove2.me/submissions/af30aedd-ba64-4772-a27c-c54db0d5a279

import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_41.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_DdSPowLeOne
import Theorems.hex_0e.hex_d0.Thm_PI_SRW_ddS_ne
import Theorems.hex_f2.hex_e0.Thm_PI_TermsAtPtFiniteW_FrameW_aaS_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.ClassCounting
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.TermsAtPtFiniteW
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW PI.TermsAtPtFiniteW.FrameW Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.ClassCounting
theorem _root_.solution (D : D7) (a : Fin D.R.rS) : aaS D a ≠ 0 := by
  rw [PI.TermsAtPtFiniteW.FrameW.aaS_eq]
  exact inv_ne_zero (pow_ne_zero _ (PI.SRW.ddS_ne D))
end Formalism.L2.S.Pv.ClassCounting
