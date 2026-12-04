-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Adj.integral_base_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:53:43.104188+00:00
-- url     : https://prove2.me/submissions/61b26c3f-13dc-401d-901d-dc20b5e51f1c

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_a5.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_ext_out
import Theorems.hex_c8.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_density_measurable
import Theorems.hex_46.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_density_lt_top
import Theorems.hex_38.hex_42.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_density_toReal
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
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
theorem _root_.solution (F : Qp r TT → ℂ) : ∫ q, F q ∂mu0 r TT = ∫ x, ((dR x : ℝ) : ℂ) * ext F x := by
  have hQ : MeasurableSet (Qset r TT) := (Qset_open r TT).measurableSet
  have e1 : ∫ q, F q ∂mu0 r TT = ∫ q : Qp r TT, ext F (q : E r) ∂mu0 r TT := by
    congr 1; funext q; simp [ext, q.2]
  rw [e1, mu0, integral_subtype_comap hQ (fun x => ext F x),
    setIntegral_withDensity_eq_setIntegral_toReal_smul density_measurable (ae_of_all _ fun x => density_lt_top x) _ hQ,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [ext_out _ hx])]
  congr 1; funext x
  rw [Complex.real_smul, density_toReal]
end Formalism.FourierDecayAlt.P.MAx2.Adj
