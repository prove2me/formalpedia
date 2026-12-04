-- Prove2me | Theorems.hex_47.hex_76.Thm_Formalism_IndefR_Seed_FrmP_dualSet_coordL
-- name    : Formalism.IndefR.Seed.FrmP.dualSet_coordL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:40:55.421149+00:00
-- url     : https://prove2.me/theorems/4776e0e5-df30-5da2-84fe-6c83a922ddf4
-- title:
--   Frm P: dual Set coord L
-- statement:
--   The Frm P construction uses the dual Set coord L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/SelfDualFramesExistOfDiagonal.lean#L38-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/SelfDualFramesExistOfDiagonal.lean#L38-L53

import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Seed.FrmP.dualSet_coordL (V : HSp D) :
    Formalism.BasicNotions.dualSet (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram (coordL V) = (coordL V : Set _) := by sorry
