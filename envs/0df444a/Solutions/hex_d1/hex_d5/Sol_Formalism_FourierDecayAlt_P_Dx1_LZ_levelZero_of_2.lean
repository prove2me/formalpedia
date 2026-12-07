-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Dx1.LZ.levelZero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:54:15.150511+00:00
-- url     : https://prove2.me/submissions/8cebd293-9ed8-4b3c-9dee-002b4282a211

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_9d.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_residue_operator_at_first
import Theorems.hex_ba.hex_13.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_uwG_zero
import Theorems.hex_bf.hex_82.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_smooth_of_ck
import Theorems.hex_1b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_glev0
import Theorems.hex_d8.hex_cd.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_foldT_rev
import Theorems.hex_e3.hex_de.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_beta_congr_left
import Theorems.hex_eb.hex_0d.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_QQlev
import Theorems.hex_24.hex_49.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_formLev_delta
import Theorems.hex_45.hex_f1.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_foldr_positioned
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (hSN : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (k r : ℕ)
    (z z' : Fin (2 * r + k + 1) → ℂ), inWb k r z → inWb k r z' → ∀ (F : B.Mat k r → E) (γ : B.Mat k r),
      sliceAt k r z z' F [] γ = F γ) : LevelZero := by
  intro k r Wp Wq _ _ _ _ _ _ T s ν' m₀ top F w hF hG
  have h0 : 0 < r + 1 := Nat.succ_pos r
  have hloc : IsLocPt ([] : C.LPt) 0 := ⟨by simp, rfl⟩
  unfold RRplace
  rw [dif_pos ⟨hloc, hloc⟩, dif_pos (Nat.zero_le r)]
  refine (formLev_delta T s h0 w _ F ?_).trans ?_
  · intro a
    funext γ
    show sliceAt k r T.base.z T.base.z' (uwG k r T.base.z T.base.z' F 0 (Nat.zero_le r) w a) [] (castM _ γ) =
      (if a = Wd.e1 then F else 0) γ
    refine (hSN _ k r _ _ T.base.z_mem T.base.z'_mem _ _).trans ?_
    rw [uwG_zero]
    split_ifs <;> rfl
  · unfold RRlev
    rw [residue_operator_at_first (fun Y a b => z0_QQlev T s ⟨0, h0⟩ Y a b) (positionted w) hG F]
    have e : (positionted w).reverse.foldr (fun l H => ap (QQlev T s ⟨0, h0⟩ l.pt 0 0) H) F = foldT k r s w.reverse F := by
      rw [foldr_positioned (fun Y H => ap (QQlev T s ⟨0, h0⟩ Y 0 0) H)]
      rfl
    rw [e]
    unfold C7.principalHermitianLattice
    apply beta_congr_left
    intro g hg
    exact foldT_rev s w (smooth_of_ck hF) g (glev0 hg)
end Formalism.FourierDecayAlt.P.Dx1.LZ
