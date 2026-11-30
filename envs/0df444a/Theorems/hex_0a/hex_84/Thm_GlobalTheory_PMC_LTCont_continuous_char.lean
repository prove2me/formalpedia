-- Prove2me | Theorems.hex_0a.hex_84.Thm_GlobalTheory_PMC_LTCont_continuous_char
-- name    : GlobalTheory.PMC.LTCont.continuous_char
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:14:55.335122+00:00
-- url     : https://prove2.me/theorems/0a846ce3-eb5d-538a-bb30-8d12fda7e834
-- title:
--   LTCont: continuous char
-- statement:
--   The LTCont construction uses the continuous char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LubinTateCharacterContinuous.lean#L131-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LubinTateCharacterContinuous.lean#L131-L146

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_0d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramifiedExtension
import Definitions.hex_12.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LubinTateCharacterContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup GlobalTheory.PZ.LTExist
open GlobalTheory GlobalTheory.PMC GlobalTheory.PMC.LTCont
variable {l : ℕ} [Fact l.Prime]
attribute [local instance] omRel om_isValuativeTopology om_valuativeExtension finExt_finiteDimensional

theorem GlobalTheory.PMC.LTCont.continuous_char {K : FinExt l} {χ : ↥(GK K) →* (↥K.1)ˣ} {π : ↥(OL K)} {z : ℕ → Om l}
    (h : LTData K χ π z) : Continuous (fun g : ↥(GK K) => ((χ g : (↥K.1)ˣ) : ↥K.1)) := by sorry
