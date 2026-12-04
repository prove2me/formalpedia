-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.emb2_mulVec_incV_x_and_complement_x
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:55:00.864562+00:00
-- url     : https://prove2.me/submissions/2d04ea76-0c3e-4a09-bf10-51dd6c7debeb

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_74.hex_ce.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
import Definitions.hex_75.hex_bd.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_EmbMMul
import Definitions.hex_00.hex_43.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_Emb2DiaMulVecIncVY
import Theorems.hex_1a.hex_f1.Thm_PositivityTheory_ThKEnd_Two_cols_vec
import Theorems.hex_6f.hex_6a.Thm_PositivityTheory_ThKEnd_Two_cols_map
import Theorems.hex_97.hex_68.Thm_PositivityTheory_ThKEnd_Two_mat_emb2_eq_embM
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_56.hex_2f.Thm_PositivityTheory_ThKEnd_Grp_incM_mulVec
import Theorems.hex_f6.hex_78.Thm_PositivityTheory_ThKEnd_Two_Dual_embX
import Theorems.hex_20.hex_df.Thm_PositivityTheory_ThKEnd_Two_Dual_map
import Theorems.hex_ab.hex_a0.Thm_PositivityTheory_ThKG_Tow_Levi_cA_cA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix MatrixGroups Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {d d₁ d₂ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {W₂ : Spc F E d₂} {H : Plane E d d₁} {H₁ : Plane E d₁ d₂}
variable (h : IsCMExt F E σ) (hJ : ∀ i j, σ (W.J j i) = -W.J i j) (hH : IsPlane σ H W W₁) (hH₁ : IsPlane σ H₁ W₁ W₂)
include h hJ hH hH₁
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution (g : SL(2, AE F E)) :
    mat (emb2 h hJ hH hH₁ g) *ᵥ incV F H.x = g.1 0 0 • incV F H.x + g.1 1 0 • incV F (H.ι *ᵥ H₁.x) ∧
    mat (emb2 h hJ hH hH₁ g) *ᵥ incV F (H.ι *ᵥ H₁.x) = g.1 0 1 • incV F H.x + g.1 1 1 • incV F (H.ι *ᵥ H₁.x) := by
  have e := ((dual2 h hJ hH hH₁).map (c' := cA σ) (inclR (F := F) (AF F)) (fun _ => rfl) (cA_cA h)).embX g.1 ((g⁻¹).1.map (cA σ))ᵀ
  rw [cols_map] at e
  rw [← cols_vec _ _ fun i => g.1 i 0, ← cols_vec _ _ fun i => g.1 i 1, mat_emb2_eq_embM, incM_mulVec, incM_mulVec, ← cols_map H.y]
  exact ⟨funext fun i => congrFun (congrFun e i) 0, funext fun i => congrFun (congrFun e i) 1⟩
end PositivityTheory.ThKEnd.Two
