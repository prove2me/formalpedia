-- Prove2me | solution 1 for Formalism.L2.Th1.E.Shape.px_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:52:04.035958+00:00
-- url     : https://prove2.me/submissions/f11cac3f-468c-42e4-bb51-1274bb829927

import Definitions.hex_5a.hex_20.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementT
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_37.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SeriesSubgroup
import Definitions.hex_0f.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ConstantCoeffInvTDen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.Shape
variable {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
namespace Formalism.L2.Th1.E.Shape
theorem _root_.solution (Q : W.toAffine.Point) : px W (-Q) = px W Q := by
  cases Q <;> rfl
end Formalism.L2.Th1.E.Shape
