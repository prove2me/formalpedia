-- Prove2me | Theorems.hex_0d.hex_9a.Thm_Formalism_L2_Forms_sgTG_fm
-- name    : Formalism.L2.Forms.sgTG_fm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:30:11.137313+00:00
-- url     : https://prove2.me/theorems/0d9a5bd0-5904-5c82-9b6a-211fa7b4636c
-- title:
--   Forms: sg TG fm
-- statement:
--   The Forms construction uses the sg TG fm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwPGen.lean#L86-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwPGen.lean#L86-L86

import Definitions.hex_4b.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwAll
import Definitions.hex_0a.hex_43.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwPGen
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
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7}

theorem Formalism.L2.Forms.sgTG_fm (u : D.what₂.Word) : sgTG (D.fm u) = sgT u := by sorry
