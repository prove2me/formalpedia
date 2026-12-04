-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_unitary_upper_triangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:41:43.712486+00:00
-- url     : https://prove2.me/submissions/9fd15fd9-9bc4-459a-be68-018ec6053c42

import Mathlib
import Definitions.hex_52.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaUnitaryUpperTriangular
import Definitions.hex_ec.hex_e2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_IwasawaUnitaryAdelic_IUAIwa
import Definitions.hex_40.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviModulusOneLinearReductiveExpMulExpStatement
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_64.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraAnalyticityStatement
import Definitions.hex_9f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudoCoefficientUnitaryPqStatement
import Definitions.hex_a1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraCharactersOfInputsStatement
import Definitions.hex_28.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaUnitaryUpperTriangularStatement
import Theorems.hex_9a.hex_7d.Thm_GlobalTheory_CompanionTheory_QR_exists_unitary_mul_blockTriangular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {m : ℕ} (g : Matrix (Fin m) (Fin m) ℂ), IsUnit g → ∃ k ∈ Matrix.unitaryGroup (Fin m) ℂ, ∃ b : Matrix (Fin m) (Fin m) ℂ, g = k * b ∧ b.BlockTriangular id := by
  first | exact @GlobalTheory.CompanionTheory.QR.exists_unitary_mul_blockTriangular | exact GlobalTheory.CompanionTheory.QR.exists_unitary_mul_blockTriangular | (intros; apply GlobalTheory.CompanionTheory.QR.exists_unitary_mul_blockTriangular <;> assumption)
end _root_.GlobalTheory.T
