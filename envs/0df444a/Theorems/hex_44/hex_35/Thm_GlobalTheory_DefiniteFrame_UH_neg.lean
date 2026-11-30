-- Prove2me | Theorems.hex_44.hex_35.Thm_GlobalTheory_DefiniteFrame_UH_neg
-- name    : GlobalTheory.DefiniteFrame.UH_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:46:11.040553+00:00
-- url     : https://prove2.me/theorems/443531f9-05ca-511b-84c6-d58a32ef6afa
-- title:
--   Definite Frame: UH neg
-- statement:
--   The Definite Frame construction uses the UH neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteHermitianEqPmGramUnitaryCompact.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteHermitianEqPmGramUnitaryCompact.lean#L61-L63

import Mathlib
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_bd.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteHermitianEqPmGramUnitaryCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.DefiniteFrame

theorem GlobalTheory.DefiniteFrame.UH_neg {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Formalism.QuantumDeterminants.UH (-H) = Formalism.QuantumDeterminants.UH H := by sorry
