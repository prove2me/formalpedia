-- Prove2me | solution 1 for PositivityTheory.ThKG.Leaves.kConst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:24:42.564043+00:00
-- url     : https://prove2.me/submissions/8d6ece85-6a1b-4c2f-a913-883d01b54861

import Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
import Definitions.hex_89.hex_d1.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_CtSmallCone
import Theorems.hex_49.hex_88.Thm_PositivityTheory_ThKG_Leaves_claim
import Theorems.hex_da.hex_4e.Thm_PositivityTheory_ThKG_Leaves_polConst_of
import Theorems.hex_a6.hex_40.Thm_PositivityTheory_ThKG_Leaves_isConst_of
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Leaves
variable (L : Leaves)
include L
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
variable {R : RealMaps F a a'} {Rf : FinMaps F a a'}
namespace PositivityTheory.ThKG.Leaves
theorem _root_.solution : KConst := by
  intro F E _ _ _ _ _ σ B a a' G X om om' R Rf m
  obtain ⟨⟨c, hc, pc⟩, -, Φ', ⟨h1, so⟩, hne⟩ := L.claim m
  obtain ⟨Φ, pm⟩ := (L.matchEx F E σ B _ _ G X om om' R Rf m).2.1 Φ' h1
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  have u : ∀ c', IsConst B G X om om' R Rf c' → c' = c := fun c' h =>
    mul_right_cancel₀ hx ((L.polConst_of m h Φ Φ' so pm x).symm.trans (pc Φ Φ' so pm x))
  exact ⟨⟨Φ', so, hne⟩, ⟨c, L.isConst_of m pc, u⟩, fun c' h => u c' h ▸ hc⟩
end PositivityTheory.ThKG.Leaves
