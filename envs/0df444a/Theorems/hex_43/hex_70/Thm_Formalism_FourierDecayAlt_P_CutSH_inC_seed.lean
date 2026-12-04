-- Prove2me | Theorems.hex_43.hex_70.Thm_Formalism_FourierDecayAlt_P_CutSH_inC_seed
-- name    : Formalism.FourierDecayAlt.P.CutSH.inC_seed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:10:58.641153+00:00
-- url     : https://prove2.me/theorems/43701c94-7521-5f47-a675-30659af828ff
-- title:
--   Cut SH: in C seed
-- statement:
--   The Cut SH construction uses the in C seed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHAsm.lean#L118-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHAsm.lean#L118-L137

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_6b.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelPointCoordinates
import Definitions.hex_dd.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHAsm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par} {T : D.LevTower P.k P.r Wp Wq} {j : ℕ} {hj : j + 1 ≤ P.r}

theorem Formalism.FourierDecayAlt.P.CutSH.inC_seed (h6 : CellTie) (h7 : SliceFamGood) (h8 : SliceFamJF)
    (hP : IsPlace P T.base.z T.base.z' T.base.π T.base.π') (hT : D.TowerNormalised T)
    (hPj : IsPlace (JC.parLev P j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π')
    (hPs : IsPlace (JC.parLev P (j + 1)) (T.bs (j + 1)).z (T.bs (j + 1)).z' (T.bs (j + 1)).π (T.bs (j + 1)).π')
    (F : B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)) (hF : JFOKCpt (JC.parLev P j) (T.bs j).z (T.bs j).z' F)
    (Φ : RadSp P.k (P.r - j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π')
    (hΦ : IsRadJF (JC.parLev P j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π' (T.bs j) F Φ) :
    InC T j hj Φ := by sorry
