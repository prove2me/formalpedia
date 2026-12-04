-- Prove2me | Theorems.hex_40.hex_9f.Thm_Formalism_L2_SG_KappaOffDiagonal_PgLe_finrank_F
-- name    : Formalism.L2.SG.KappaOffDiagonal.PgLe.finrank_F
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:17:01.702089+00:00
-- url     : https://prove2.me/theorems/409f4e81-60b9-5a8e-b399-d58887119a76
-- title:
--   Pg Le: finrank F
-- statement:
--   The Pg Le construction uses the finrank F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ExpQuarterMulExpQuarterLeTwo.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ExpQuarterMulExpQuarterLeTwo.lean#L15-L26

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_73.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ExpQuarterMulExpQuarterLeTwo
import Theorems.hex_52.hex_43.Thm_Formalism_MainNotions_Gaps_LevGap_finrank_F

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.KappaOffDiagonal.PgLe
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.KappaOffDiagonal.PgLe.finrank_F {D : D7} (X : HidaSetting D) : Module.finrank ℚ X.B.I.F = D.R.f := by sorry
