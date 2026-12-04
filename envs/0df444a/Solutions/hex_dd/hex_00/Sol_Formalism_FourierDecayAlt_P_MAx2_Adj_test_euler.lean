-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Adj.test_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:53:00.37981+00:00
-- url     : https://prove2.me/submissions/92c16d1a-09a7-4d1d-9122-0ac0596055ca

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_a5.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_ext_out
import Theorems.hex_c1.hex_e2.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_test_zero_near
import Theorems.hex_73.hex_1a.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_wirt_zero_of_near
import Theorems.hex_e7.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_An_eulerQ_apply
import Theorems.hex_86.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_of_mem
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.Adj
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.Adj
theorem _root_.solution (v : M.Var r) {f : SmQ r TT} (hf : f ∈ Test r TT) : eulerQ v f ∈ Test r TT := by
  have hs : Function.support (ext ((eulerQ v f : SmQ r TT) : Qp r TT → ℂ)) ⊆ tsupport (ext (f : Qp r TT → ℂ)) := by
    intro x hx
    by_contra hn
    apply hx
    by_cases hq : x ∈ Qset r TT
    · rw [ext_of_mem _ hq, eulerQ_apply]
      simp only
      rw [wirt_zero_of_near v (test_zero_near hn), mul_zero]
    · exact ext_out _ hq
  refine ⟨hf.1.mono' hs, ?_⟩
  exact (closure_minimal hs (isClosed_tsupport _)).trans hf.2
end Formalism.FourierDecayAlt.P.MAx2.Adj
