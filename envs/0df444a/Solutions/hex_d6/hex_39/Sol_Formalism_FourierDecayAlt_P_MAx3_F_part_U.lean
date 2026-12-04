-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.part_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:10:30.784787+00:00
-- url     : https://prove2.me/submissions/e1998e7e-1f87-46cd-a796-53427855fd33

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
import Theorems.hex_8e.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_F_apply_matrix_vector
import Theorems.hex_03.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx3_F_act_diag
import Theorems.hex_27.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cs_real
import Theorems.hex_39.hex_75.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_diag
import Theorems.hex_80.hex_bf.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_diag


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
set_option maxHeartbeats 1000000
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (hTT : 0 ≤ P.TT) (hOK : P.OK) (hl1 : 1 ≤ l) (hlk : l ≤ P.k) (j : M.Ty P → SmQ P.r P.TT)
    (Y : ℝ) (w : List ℝ) (hcw : M.CutWord P l (wordP (Y :: w)))
    (hX : ∀ (i : Iota P w.length) (q : Qp P.r P.TT),
      Xw P l L (ju P j) w q i = evQ P (actA P (gRw P (DQ P) L l w (ixOf P w.length i).1) j (ixOf P w.length i).2) q)
    (hg1 : g1 P L w Y = gv L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) 0)
    (hg2 : g2 P l L w Y = gv L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) 1)
    (hDn : ∀ b : Fin 2, DnM L (ofWord L (startM P (DQ P) l) (wordP w)) w.length ((Y : ℝ) : ℂ) b b =
      Matrix.diagonal fun e => sc P (DQ P) (zw P ^ (w.length + 1)) *
        kap P (DQ P) (fun π => cs (M.x0 P l π) (M.qC P) (wordP (Y :: w)) (Fin.snoc (α := fun _ => Fin 2) e b)))
    (b : Fin 2) (B : Bool) (hB : (if B then (1 : Fin 2) else 0) = b) (i' : Iota P w.length) (q : Qp P.r P.TT) :
    ((dwW P l (Y :: w) q (B, i') : ℝ) : ℂ) * gL P l L w Y (Xw P l L (ju P j) w) q (B, i') =
      evQ P (actA P (∑ e1, (DnM L (ofWord L (startM P (DQ P) l) (wordP w)) w.length ((Y : ℝ) : ℂ) b b *
        gv L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) b) (ixOf P w.length i').1 e1 *
        gRw P (DQ P) L l w e1) j (ixOf P w.length i').2) q := by
  have hgX : gL P l L w Y (Xw P l L (ju P j) w) q (B, i') =
      evQ P (actA P (∑ e1, gv L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) b (ixOf P w.length i').1 e1 *
        gRw P (DQ P) L l w e1) j (ixOf P w.length i').2) q := by
    show wordModuleApply P (if B then g2 P l L w Y else g1 P L w Y) (Xw P l L (ju P j) w) q i' = _
    rw [apply_matrix_vector P _ _ j _ hX q i']
    subst hB
    cases B
    · rw [if_neg (by decide), hg1]; rfl
    · rw [if_pos rfl, hg2]; rfl
  rw [hgX, hDn b, act_diag hTT]
  have hre := cs_real hOK hl1 hlk (wordP (Y :: w)) hcw (ixOf P w.length i').2
    (Fin.snoc (α := fun _ => Fin 2) (ixOf P w.length i').1 b)
  show ((Wq P q ^ (w.length + 1) * (cs (M.x0 P l (ixOf P w.length i').2) (M.qC P) (wordP (Y :: w))
    (Fin.snoc (α := fun _ => Fin 2) (ixOf P w.length i').1 (if B then 1 else 0))).re : ℝ) : ℂ) * _ = _
  rw [hB]
  push_cast
  rw [hre]
end Formalism.FourierDecayAlt.P.MAx3.F
