-- Prove2me | Theorems.hex_37.hex_83.Thm_Formalism_L2_SG_NonRelPf_qsmul_apply
-- name    : Formalism.L2.SG.NonRelPf.qsmul_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:32:06.696794+00:00
-- url     : https://prove2.me/theorems/3783178b-ece2-5a33-8c4e-4213caff2e08
-- title:
--   Non Rel Pf: qsmul apply
-- statement:
--   The Non Rel Pf construction uses the qsmul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/LiePowRPerp.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/LiePowRPerp.lean#L18-L18

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NonRelPf
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
attribute [local instance] qMod

theorem Formalism.L2.SG.NonRelPf.qsmul_apply (q : ℚ) (A : Module.End E S.V) (x : S.V) : (q • A) x = (algebraMap ℚ E q) • A x := by sorry
