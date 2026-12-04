-- Prove2me | Theorems.hex_20.hex_29.Thm_Formalism_L2_Forms_brExists_of_rest
-- name    : Formalism.L2.Forms.brExists_of_rest
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:07:07.032878+00:00
-- url     : https://prove2.me/theorems/2029eca5-242d-5ebf-8dc6-2b07b364c165
-- title:
--   Forms: br Exists of rest
-- statement:
--   The Forms construction uses the br Exists of rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrCl.lean#L153-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrCl.lean#L153-L159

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

theorem Formalism.L2.Forms.brExists_of_rest (hL : LowerLevelCompatible Tf)
    (gP : D.what₂.places.Pl → (D.fm u).clsP → D.what₂.Tau → GL (Fin (D.R.N D.R.m - 1)) ℂ) (h : PendRest Tf B gP) :
    ∃ P : Pend D u, ArchimedeanSignatureMatching P := by sorry
