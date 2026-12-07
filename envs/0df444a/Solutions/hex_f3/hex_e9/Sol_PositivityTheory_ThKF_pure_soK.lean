-- Prove2me | solution 1 for PositivityTheory.ThKF.pure_soK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:41:29.867918+00:00
-- url     : https://prove2.me/submissions/527431e1-ef13-4fcb-90d3-423a845ebca9

import Definitions.hex_84.hex_64.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_UpdSelf
import Definitions.hex_90.hex_06.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ActsComp
import Definitions.hex_49.hex_7b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RinfZero
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_4b.hex_9d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsMaximalCompactInfinite
import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Definitions.hex_3c.hex_90.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Kills0Of
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_d2.hex_63.Thm_P2M_PositivityTheory_ThKG_pairV__640b72633b7a
import Theorems.hex_99.hex_38.Thm_PositivityTheory_ThKF_intersection_update_fsHerm_neg_one
import Theorems.hex_29.hex_a5.Thm_PositivityTheory_ThKF_pureAct
import Theorems.hex_75.hex_21.Thm_PositivityTheory_ThKF_upd_cof
import Theorems.hex_b5.hex_84.Thm_PositivityTheory_ThKF_upd_sb
import Theorems.hex_0c.hex_43.Thm_PositivityTheory_ThKF_upd_self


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}
namespace PositivityTheory.ThKF
theorem _root_.solution (m : IsTriple B G X om om') (f : SInf F _) {φ} (h1 : ∀ u, φ u ∈ SB _) (h2 : ∀ᶠ u in cofinite, φ u = G.M'.vac u)
    {x} (hx : x ∈ Submodule.span ℂ (G.M'.SoLoc B.ψ B.τ₁)) : pure f (upd φ B.v₁ x) ∈ G.M'.So B.ψ B.τ₁ := by
  obtain ⟨j, hj, -⟩ := intersection_update_fsHerm_neg_one pureAct (PositivityTheory.ThKG.pairV' m) f h1 h2 B.v₁
  rw [← hj]
  refine (Submodule.span_le (p := (G.M'.So B.ψ B.τ₁).comap j)).2 (fun y hy => ?_) hx
  show j y ∈ G.M'.So B.ψ B.τ₁
  rw [hj]
  exact Submodule.subset_span ⟨f, _, upd_sb h1 hy.1, upd_cof h2 _ _, by rwa [upd_self], rfl⟩
end PositivityTheory.ThKF
