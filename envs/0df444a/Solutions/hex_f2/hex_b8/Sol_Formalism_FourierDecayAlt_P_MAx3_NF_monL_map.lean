-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.monL_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:11:06.963652+00:00
-- url     : https://prove2.me/submissions/f44dd2c7-5d60-4b40-89ca-1cae4213a2ab

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_69.hex_54.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_cast_pair
import Theorems.hex_b1.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_apply_matrix_cast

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r)
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution (u : Qp P.r P.TT → M.Ty P → ℂ) (t s : ℝ) :
    ∀ (w : List ℝ) (h : Iota P (w.map (· + s)).length = Iota P w.length) (q : Qp P.r P.TT)
      (k : Iota P (w.map (· + s)).length), monL P L u t (w.map (· + s)) q k = monL P L u (t + s) w q (cast h k)
  | [], h, q, k => rfl
  | y :: w, h, q, k => by
    have hl : (w.map (· + s)).length = w.length := List.length_map _
    have h' : Iota P (w.map (· + s)).length = Iota P w.length := congrArg (Iota P) hl
    have ih := solution u t s w h'
    rw [cast_pair P hl h h' k]
    show wordModuleApply P (io (if k.1 then lb L (((y + s : ℝ) : ℂ) + t) else la L (((y + s : ℝ) : ℂ) + t)))
        (monL P L u t (w.map (· + s))) q k.2 =
      wordModuleApply P (io (if k.1 then lb L ((y : ℂ) + ((t + s : ℝ) : ℂ)) else la L ((y : ℂ) + ((t + s : ℝ) : ℂ))))
        (monL P L u (t + s) w) q (cast h' k.2)
    have hc : ((y + s : ℝ) : ℂ) + t = (y : ℂ) + ((t + s : ℝ) : ℂ) := by push_cast; ring
    rw [hc, show monL P L u t (w.map (· + s)) = fun q k' => monL P L u (t + s) w q (cast h' k') from
      funext fun q => funext fun k' => ih q k']
    exact apply_matrix_cast P hl _ _ h' q k.2
end Formalism.FourierDecayAlt.P.MAx3.NF
