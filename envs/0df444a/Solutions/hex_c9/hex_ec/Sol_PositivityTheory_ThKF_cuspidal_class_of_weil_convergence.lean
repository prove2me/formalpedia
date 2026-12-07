-- Prove2me | solution 1 for PositivityTheory.ThKF.cuspidal_class_of_weil_convergence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:14:06.908729+00:00
-- url     : https://prove2.me/submissions/ed450e86-34e6-4af5-bb88-044136e9a1ea

import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Definitions.hex_16.hex_4f.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CuspidalClassOfWeilConvergence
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
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
  {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}
namespace PositivityTheory.ThKF
theorem _root_.solution (hW : WeilConv) (hp : IsPair B M χX χW om r s r' s') (h : d + 2 * min r s < 2 * n ∨ min r s = 0) :
    Cls0 M om (schA F _) :=
  have := hW F E σ B n d X W M χX χW om r s r' s' hp h
  ⟨le_rfl, fun Φ hΦ => (this.1 Φ hΦ).1, fun ψ hψ _ g => this.2 ψ hψ g⟩
end PositivityTheory.ThKF
