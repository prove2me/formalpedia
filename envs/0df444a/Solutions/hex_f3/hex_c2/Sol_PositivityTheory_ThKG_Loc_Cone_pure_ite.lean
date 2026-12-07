-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.pure_ite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:20:28.873488+00:00
-- url     : https://prove2.me/submissions/b4ff5a09-14c0-4327-bf62-dba099c4b5d2

import Definitions.hex_a0.hex_3c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ActsRhoFin
import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_d6.hex_30.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PureIte
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_83.hex_2b.Thm_PositivityTheory_ThKF_pure_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution {κ : Type} [Fintype κ] {w : ∀ v : Pl F, (κ → Fv F v) → ℂ} (hw : Std w) (T : Finset (Pl F)) (f : SInf F κ)
    (A : ∀ v : Pl F, (κ → Fv F v) → ℂ) (x : κ → AF F) :
    pure f (fun v => if v ∈ T then A v else w v) x = f (fun i => evI F (x i)) * ((∏ v ∈ T, A v fun i => evFin F v (x i)) *
      ∏ᶠ (v) (_ : v ∉ T), w v fun i => evFin F v (x i)) := by
  have e : (fun v => if v ∈ T then A v else w v) = ext w T fun v => A v := funext fun v => by
    unfold ext; split_ifs <;> rfl
  rw [e, pure_ext hw, Finset.prod_coe_sort T fun v => A v fun i => evFin F v (x i)]
end PositivityTheory.ThKG.Loc.Cone
