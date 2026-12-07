-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.levi_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:11:57.648165+00:00
-- url     : https://prove2.me/submissions/cfa87d79-2ebf-4b7f-b902-0f23aca9ff6d

import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_33.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LeviEx
import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
import Theorems.hex_e1.hex_d0.Thm_PositivityTheory_ThKG_Loc_at_mul_left
import Theorems.hex_5d.hex_fa.Thm_PositivityTheory_ThKG_Loc_at_mul_right
import Theorems.hex_93.hex_dc.Thm_PositivityTheory_ThKG_Loc_det_skew
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_5b.hex_8f.Thm_GlobalTheory_ThK_Dbl_incM_mul
import Theorems.hex_59.hex_f2.Thm_GlobalTheory_VacAny_at_mul_left
import Theorems.hex_95.hex_0a.Thm_GlobalTheory_VacAny_at_mul_right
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
namespace PositivityTheory.ThKG.Loc
theorem _root_.solution {B : Base F E} {i₀ i₁ r s : ℕ} (hH : H'.IsAdapted σ B W W₁ i₀ i₁) (hW : W₁.IsSkew σ B r s) {R : Type} [Zero R]
    {ev : AF F → R} {t} {h₁ : UA σ W₁.J} {m : UA σ W.J} (a : IsLevi H' t h₁ m) (hm : m ∈ UAt σ W ev) : h₁ ∈ UAt σ W₁ ev := by
  have hd : IsUnit W₁.Jᵀ.det := by rw [Matrix.det_transpose]; exact (det_skew hW).isUnit
  let P : Matrix (Fin d₁) (Fin d) E := W₁.Jᵀ⁻¹ * ((H'.ι.map σ)ᵀ * W.Jᵀ)
  have hP : P * H'.ι = 1 := by
    have := congrArg Matrix.transpose hH.gram
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at this
    rw [Matrix.mul_assoc, Matrix.mul_assoc, this, Matrix.nonsing_inv_mul _ hd]
  have hP' : incM F P * incM F H'.ι = 1 := by
    rw [← GlobalTheory.ThK.Dbl.incM_mul, hP]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have e : mat h₁ - 1 = incM F P * ((mat m - 1) * incM F H'.ι) := by
    rw [Matrix.sub_mul, a.2.2, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc, hP', Matrix.one_mul]
  show At ev _
  rw [e]
  exact at_mul_left _ (at_mul_right hm _)
end PositivityTheory.ThKG.Loc
