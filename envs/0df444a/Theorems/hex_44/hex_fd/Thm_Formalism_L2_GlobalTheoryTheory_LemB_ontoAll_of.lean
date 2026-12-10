-- Prove2me | Theorems.hex_44.hex_fd.Thm_Formalism_L2_GlobalTheoryTheory_LemB_ontoAll_of
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.ontoAll_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T08:19:45.986678+00:00
-- url     : https://prove2.me/theorems/44fd50cb-0f50-5c92-a32a-6efabdd950f8
-- title:
--   Lem B: onto All of
-- statement:
--   The Lem B construction uses the onto All of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/SecondBranchOfRationality.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/SecondBranchOfRationality.lean#L70-L71

import Definitions.hex_51.hex_6f.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_MixedChange
import Definitions.hex_c0.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_DuCount
import Definitions.hex_a3.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchOfRationality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Classical
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LemB.ontoAll_of (hRC : RatInC D u) (hRG : RatGL D u) : OntoAll D u := by sorry
