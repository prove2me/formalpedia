-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.uat_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:45:24.643139+00:00
-- url     : https://prove2.me/submissions/a87e4153-233c-465f-b75b-1a378e36318f

import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_33.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LeviEx
import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
import Theorems.hex_f4.hex_01.Thm_PositivityTheory_ThKG_Loc_mat_inv_mul
import Theorems.hex_e1.hex_d0.Thm_PositivityTheory_ThKG_Loc_at_mul_left
import Theorems.hex_59.hex_f2.Thm_GlobalTheory_VacAny_at_mul_left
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
theorem _root_.solution {R : Type} [Zero R] {ev : AF F → R} {g : UA σ W.J} (a : g ∈ UAt σ W ev) : g⁻¹ ∈ UAt σ W ev := fun u hu => by
  have e : mat g⁻¹ - 1 = -(mat g⁻¹ * (mat g - 1)) := by rw [Matrix.mul_sub, mat_inv_mul, Matrix.mul_one, neg_sub]
  rw [e, smul_neg, at_mul_left _ a u hu, neg_zero]
end PositivityTheory.ThKG.Loc
