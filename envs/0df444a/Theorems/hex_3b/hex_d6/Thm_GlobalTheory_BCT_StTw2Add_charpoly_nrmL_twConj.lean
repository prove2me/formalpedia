-- Prove2me | Theorems.hex_3b.hex_d6.Thm_GlobalTheory_BCT_StTw2Add_charpoly_nrmL_twConj
-- name    : GlobalTheory.BCT.StTw2Add.charpoly_nrmL_twConj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:02:18.052967+00:00
-- url     : https://prove2.me/theorems/3bd60c01-d839-5041-a203-3c16ed95ad93
-- title:
--   St Tw2 Add: charpoly nrm L tw Conj
-- statement:
--   The St Tw2 Add construction uses the charpoly nrm L tw Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyNrmLTwConj.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyNrmLTwConj.lean#L63-L65

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_12.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTwistedOrbitLocalFiniteness
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_5c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgEqOfLeRightStabiliser
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.StTw2Add
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.BCT.StTw2Add.charpoly_nrmL_twConj (hU : Unr E) (n : ℕ) (w : Pl E) (x g : GLw n w) :
    (nrmL n w (g⁻¹ * x * thL n w g)).val.charpoly = (nrmL n w x).val.charpoly := by sorry
