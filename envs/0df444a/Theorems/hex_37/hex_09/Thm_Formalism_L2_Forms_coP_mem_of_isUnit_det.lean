-- Prove2me | Theorems.hex_37.hex_09.Thm_Formalism_L2_Forms_coP_mem_of_isUnit_det
-- name    : Formalism.L2.Forms.coP_mem_of_isUnit_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:09:31.62149+00:00
-- url     : https://prove2.me/theorems/37095ef6-c9c4-5c42-a01c-e9f60c4ae0af
-- title:
--   Forms: co P mem of is Unit det
-- statement:
--   The Forms construction uses the co P mem of is Unit det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrCl.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrCl.lean#L83-L89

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
variable (Tf : FormsTied D u)
  (B : D.what₂.places.Pl → (D.fm u).clsP → Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E)
  (hB : ∀ w c, IsUnit (B w c).det)
include hB

theorem Formalism.L2.Forms.coP_mem_of_isUnit_det : ∀ w, ∀ z ∈ (D.fm u).ptC, ∀ c, coPT Tf B w z c ∈ Formalism.MainNotions.product_first_zeroth_parts.CSpan (D.fm u).sg := by sorry
