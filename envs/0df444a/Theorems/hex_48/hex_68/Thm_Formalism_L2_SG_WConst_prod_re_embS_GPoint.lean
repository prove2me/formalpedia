-- Prove2me | Theorems.hex_48.hex_68.Thm_Formalism_L2_SG_WConst_prod_re_embS_GPoint
-- name    : Formalism.L2.SG.WConst.prod_re_embS_GPoint
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:01:53.800254+00:00
-- url     : https://prove2.me/theorems/48689e8e-a19e-5427-bae9-37d0fcf2c532
-- title:
--   WConst: prod re emb S GPoint
-- statement:
--   The WConst construction uses the prod re emb S GPoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/WeightConstA.lean#L174-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/WeightConstA.lean#L174-L189

import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WConst
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.RealObj Formalism.MainNotions.S.LocalSplitGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.SG.WConst.prod_re_embS_GPoint (T T' : ℕ) (w : Point D.host.E (D.R.rS + 1)) (hT : TotPos (Gpt T T' w)) :
    ∏ τ : D.what₂.Tau, (Formalism.MainNotions.S.embS D τ (Gpt T T' w)).re =
      Real.sqrt ((|Algebra.norm ℚ (Gpt T T' w)| : ℚ) : ℝ) := by sorry
