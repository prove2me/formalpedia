-- Prove2me | Theorems.hex_13.hex_d7.Thm_Formalism_L2_Forms_bZg_isUnit
-- name    : Formalism.L2.Forms.bZg_isUnit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:08:19.730059+00:00
-- url     : https://prove2.me/theorems/13d7e1d2-b126-5b58-b1a2-4cdda36accb8
-- title:
--   Forms: b Zg is Unit
-- statement:
--   The Forms construction uses the b Zg is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrCl.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrCl.lean#L17-L27

import Definitions.hex_f7.hex_e4.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrRow
import Definitions.hex_11.hex_8c.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Matrix
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.Forms.bZg_isUnit (Tf : FormsTied D u) (B' : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E) (hB' : IsUnit B'.det) :
    IsUnit (bZg u Tf.til.z0 B').det := by sorry
