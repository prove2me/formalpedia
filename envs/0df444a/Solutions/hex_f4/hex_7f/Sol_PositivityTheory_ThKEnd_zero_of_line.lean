-- Prove2me | solution 1 for PositivityTheory.ThKEnd.zero_of_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:31:35.793926+00:00
-- url     : https://prove2.me/submissions/a5d2700a-7aad-4173-b8fe-94657a939678

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
open PositivityTheory PositivityTheory.ThKEnd
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
namespace PositivityTheory.ThKEnd
theorem _root_.solution (h1 : CuspOfLine) (h2 : OrthIso) (h3 : OrthAn) (h4 : PerpZero) (hT : IsTriple B G X om om')
    (hy : 1 ≤ G.p ∨ 1 ≤ G.q) {d₁ : ℕ} {W₁ : Spc F E d₁} {H' : Plane E (a + a') d₁} (hH : IsPlane σ H' G.W W₁)
    {f : UA σ G.W.J → ℂ} (hf : f ∈ Sig B G om om') (h0 : IsCT H' f 0) : f = 0 := by
  have hc := h1 F E σ B a a' G X om om' hT d₁ W₁ H' hH f hf h0
  obtain ⟨i1, i2⟩ := h2 F E σ B a a' G X om om' hT f hf hc
  obtain ⟨j1, j2⟩ := h3 F E σ B a a' G X om om' hT f hf hc
  refine h4 F E σ B a a' G X om om' hT f hf ?_ ?_
  · rcases Nat.eq_zero_or_pos G.p with hp | hp
    · exact j1 hp (by omega)
    · exact i1 hp
  · rcases Nat.eq_zero_or_pos G.q with hq | hq
    · exact j2 hq (by omega)
    · exact i2 hq
end PositivityTheory.ThKEnd
