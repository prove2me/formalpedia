-- Prove2me | Theorems.hex_35.hex_d2.Thm_GlobalTheory_PMC_LTCont_norm_lt_one
-- name    : GlobalTheory.PMC.LTCont.norm_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:14:56.022373+00:00
-- url     : https://prove2.me/theorems/35d2f3ef-2c45-5175-88f2-4c9ccdc6a996
-- title:
--   LTCont: norm lt one
-- statement:
--   The LTCont construction uses the norm lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LubinTateCharacterContinuous.lean#L123-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LubinTateCharacterContinuous.lean#L123-L129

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

theorem GlobalTheory.PMC.LTCont.norm_lt_one {K : FinExt l} {π : ↥(OL K)} (hπ : Irreducible π) : ‖((π : ↥K.1) : Om l)‖ < 1 := by sorry
