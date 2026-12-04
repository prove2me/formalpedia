-- Prove2me | Theorems.hex_32.hex_b6.Thm_Formalism_IndefR_Seed_FrmP_isFrame_one_std
-- name    : Formalism.IndefR.Seed.FrmP.isFrame_one_std
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:41:08.328342+00:00
-- url     : https://prove2.me/theorems/32b64f29-eb81-5d3a-b74c-89a403973db5
-- title:
--   Frm P: is Frame one std
-- statement:
--   The Frm P construction uses the is Frame one std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/SelfDualFramesExistOfDiagonal.lean#L66-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/SelfDualFramesExistOfDiagonal.lean#L66-L101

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
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.IndefR.Seed.FrmP.isFrame_one_std (V : HSp D) (hV : FrmC.StdLat V) :
    Formalism.L2.DIV.IsFrame (1 : GL (Fin V.rank) (EAf D)) (coordL V) := by sorry
