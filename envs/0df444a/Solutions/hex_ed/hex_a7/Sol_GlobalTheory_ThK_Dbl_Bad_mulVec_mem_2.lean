-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Bad.mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:07:54.238892+00:00
-- url     : https://prove2.me/submissions/f02b9af6-4b75-481f-a2d8-2d093bc6cc78

import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_96.hex_eb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CommuteTheta
import Theorems.hex_e0.hex_56.Thm_GlobalTheory_ThK_Dbl_Bad_real_latHat
import Theorems.hex_e6.hex_5f.Thm_GlobalTheory_ThK_Dbl_Bad_idem_int
import Theorems.hex_58.hex_63.Thm_GlobalTheory_ThK_Dbl_Euler_isClosed_latHat
import Theorems.hex_72.hex_a4.Thm_PositivityTheory_ThKG_Loc_Cone_at_idem
import Theorems.hex_44.hex_7a.Thm_PositivityTheory_ThKG_Loc_Cone_latHat_smul
import Theorems.hex_b4.hex_35.Thm_PositivityTheory_ThKG_Loc_Cone_tendsto_aS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Bad
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc (idem)
open PositivityTheory.ThKG.Loc.Cone
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
variable {Y : Spc F E n} {B : Base F E} {v : Pl F} {r s : ℕ}
namespace GlobalTheory.ThK.Dbl.Bad
theorem _root_.solution (hL : Y.L.IsLattice E) {A : Matrix (Fin n) (Fin n) (AE F E)}
    (h : ∀ v, ∀ z ∈ latHat Y, At (evFin F v) z → A *ᵥ z ∈ latHat Y) {z} (hz : z ∈ latHat Y) : A *ᵥ z ∈ latHat Y := by
  have : ContinuousSMul (AF F) (AE F E) := IsModuleTopology.toContinuousSMul _ _
  have t := (tendsto_aS (F := F)).smul_const (A *ᵥ z)
  rw [one_smul] at t
  refine (Euler.isClosed_latHat hL).mem_of_tendsto t (.of_forall fun S => ?_)
  rw [aS, add_smul, ← Matrix.mulVec_smul, real_latHat hz, Matrix.mulVec_zero, zero_add, Finset.sum_smul]
  exact sum_mem fun v _ => by
    rw [← Matrix.mulVec_smul]; exact h v _ (latHat_smul (idem_int v) hz) (at_idem v z)
end GlobalTheory.ThK.Dbl.Bad
