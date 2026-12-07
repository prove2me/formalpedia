-- Prove2me | solution 1 for GlobalTheory.T.gl2_complex_iwasawa_decomposition_upper_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:47:32.619935+00:00
-- url     : https://prove2.me/submissions/e3689faf-c953-49a7-ae14-18c5591687e7

import Mathlib
import Definitions.hex_bf.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl2ComplexIwasawaDecomposition
import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f6.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl2ComplexIwasawaDecompositionStatement
import Theorems.hex_ac.hex_c3.Thm_GlobalTheory_CompanionTheory_GodementFE_Iwasawa_gl2_complex_iwasawa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ g : Matrix (Fin 2) (Fin 2) ℂ, g.det ≠ 0 → ∃ (κ : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ) (R : ℝ),
    0 < R ∧ R ^ 2 = ‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2 ∧ κ * κᴴ = 1 ∧ ‖κ.det‖ = 1 ∧
      g = !![g.det / (R : ℂ), b; 0, (R : ℂ)] * κ := by
  first | exact @GlobalTheory.CompanionTheory.GodementFE.Iwasawa.gl2_complex_iwasawa | exact GlobalTheory.CompanionTheory.GodementFE.Iwasawa.gl2_complex_iwasawa | (intros; apply GlobalTheory.CompanionTheory.GodementFE.Iwasawa.gl2_complex_iwasawa <;> assumption)
end _root_.GlobalTheory.T
