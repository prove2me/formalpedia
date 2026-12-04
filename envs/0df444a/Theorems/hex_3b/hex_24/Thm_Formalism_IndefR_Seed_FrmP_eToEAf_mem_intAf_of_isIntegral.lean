-- Prove2me | Theorems.hex_3b.hex_24.Thm_Formalism_IndefR_Seed_FrmP_eToEAf_mem_intAf_of_isIntegral
-- name    : Formalism.IndefR.Seed.FrmP.eToEAf_mem_intAf_of_isIntegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:40:49.785738+00:00
-- url     : https://prove2.me/theorems/3b24e0ee-b906-5f34-b5a2-6f4662f62617
-- title:
--   Frm P: e To EAf mem int Af of is Integral
-- statement:
--   The Frm P construction uses the e To EAf mem int Af of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/SelfDualFramesExistOfDiagonal.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/SelfDualFramesExistOfDiagonal.lean#L59-L62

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

theorem Formalism.IndefR.Seed.FrmP.eToEAf_mem_intAf_of_isIntegral {a : D.host.E} (ha : IsIntegral ℤ a) :
    eToEAf D a ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by sorry
