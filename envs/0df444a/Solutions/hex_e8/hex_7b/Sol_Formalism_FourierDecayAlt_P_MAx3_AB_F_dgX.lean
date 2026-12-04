-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AB.F_dgX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:05:58.982805+00:00
-- url     : https://prove2.me/submissions/466ee08f-e5f4-4d95-8ff6-8e588ff5a467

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
import Theorems.hex_86.hex_86.Thm_Formalism_FourierDecayAlt_P_MAx3_F_ixOf_succ
import Theorems.hex_b6.hex_b8.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_act_dg
import Theorems.hex_d1.hex_40.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_F_gX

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
open ComplexConjugate
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r) (w : List ℝ) (Y : ℝ) (ψ : ℝ → ℝ)
variable {P l L w Y ψ} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
  (hS : SitesOK (K := ℂ) (startM P (DQ P) l).QQ (sites P (DQ P)))
  (hFr : ∀ w : List ℝ, M.CutWord P l (wordP w) → IsFrame L (ofWord L (startM P (DQ P) l) (wordP w)))
  (hcw : M.CutWord P l (wordP w))
include hTTp hL hLaw hS hFr hcw
namespace Formalism.FourierDecayAlt.P.MAx3.AB
theorem _root_.solution (b : Bool) (i : Iota P w.length) (q : Qp P.r P.TT) :
    (dwW P l (Y :: w) q (b, i) : ℂ) * gL P l L w Y (Xw P l L (ju P j) w) q (b, i) =
      evQ P (actA P (uv P l L w Y b (ixOf P _ i).1) j (ixOf P _ i).2) q := by
  rw [F_gX hTTp hL hLaw hS hFr hcw, uv, PG.act_dg hTTp hL hLaw]
  unfold dwW κv
  simp only [List.length_cons]
  rw [F.ixOf_succ]
  push_cast
  ring
end Formalism.FourierDecayAlt.P.MAx3.AB
