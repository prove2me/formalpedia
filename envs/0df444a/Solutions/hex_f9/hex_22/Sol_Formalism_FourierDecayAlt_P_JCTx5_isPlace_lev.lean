-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.isPlace_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:08:55.70129+00:00
-- url     : https://prove2.me/submissions/7ef07bea-2b8a-458e-a92e-2cdce80aaab6

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Theorems.hex_13.hex_96.Thm_Formalism_FourierDecayAlt_P_JCTx5_isType_lev
import Theorems.hex_95.hex_35.Thm_Formalism_FourierDecayAlt_P_JCTx5_isType_cast
import Theorems.hex_16.hex_68.Thm_Formalism_FourierDecayAlt_P_JCTx5_tz_cast
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_82.hex_19.Thm_PI_QnLevBasicsW_level_group_isotropic_vector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.JCTx5
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (P : M.Par) (T : Formalism.FourierDecayAlt.D.LevTower P.k P.r Wp Wq) (j : Fin (P.r + 1))
    (h0 : IsPlace P T.base.z T.base.z' T.base.π T.base.π') :
    IsPlace (Formalism.FourierDecayAlt.JC.parLev P j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π' := by
  obtain ⟨hOK, -, -, hT, hT', hty, hty'⟩ := h0
  have hjr : (j : ℕ) ≤ P.r := Nat.lt_succ_iff.mp j.isLt
  have hj : (j : ℕ) + (P.r - j) = P.r := by omega
  have ez : Formalism.FourierDecayAlt.D.castV hj (liftVec P.k j (P.r - j) (T.bs j).z) = T.base.z := T.z_lev j hjr
  have ez' : Formalism.FourierDecayAlt.D.castV hj (liftVec P.k j (P.r - j) (T.bs j).z') = T.base.z' := T.z'_lev j hjr
  have hπ : (T.bs j).π = fun y => T.base.π (Formalism.FourierDecayAlt.D.castM hj (ιLev P.k j (P.r - j) y)) :=
    funext fun y => T.π_lev j hjr y
  have hπ' : (T.bs j).π' = fun y => T.base.π' (Formalism.FourierDecayAlt.D.castM hj (ιLev P.k j (P.r - j) y)) :=
    funext fun y => T.π'_lev j hjr y
  have hWb := PI.QnLevBasicsW.level_group_isotropic_vector P.k j (P.r - j) (T.bs j).z (T.bs j).z_mem
  have hWb' := PI.QnLevBasicsW.level_group_isotropic_vector P.k j (P.r - j) (T.bs j).z' (T.bs j).z'_mem
  refine ⟨⟨hOK.k_pos, hOK.T_pos, hOK.T'_pos, hOK.int_u, hOK.int_u', hOK.gap⟩, (T.bs j).z_mem, (T.bs j).z'_mem,
    ?_, ?_, ?_, ?_⟩
  · show Tz P.k (P.r - j) (T.bs j).z = P.T
    rw [← hWb.2, ← tz_cast hj, ez, hT]
  · show Tz P.k (P.r - j) (T.bs j).z' = P.T'
    rw [← hWb'.2, ← tz_cast hj, ez', hT']
  · rw [hπ]
    exact isType_lev (i := j) (r' := P.r - j) (T.bs j).z (fun g => T.base.π (Formalism.FourierDecayAlt.D.castM hj g)) P.u
      (isType_cast hj (liftVec P.k j (P.r - j) (T.bs j).z) T.base.π P.u (by rw [ez]; exact hty))
  · rw [hπ']
    exact isType_lev (i := j) (r' := P.r - j) (T.bs j).z' (fun g => T.base.π' (Formalism.FourierDecayAlt.D.castM hj g)) P.u'
      (isType_cast hj (liftVec P.k j (P.r - j) (T.bs j).z') T.base.π' P.u' (by rw [ez']; exact hty'))
end Formalism.FourierDecayAlt.P.JCTx5
