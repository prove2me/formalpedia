-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:52.824079+00:00
-- url     : https://prove2.me/submissions/578e8bba-be39-4e5a-a705-fbb0d18e72e4

import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_24.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_SigReOf
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a9.hex_76.Thm_PositivityTheory_ThKG_pure_eq_pureA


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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG PositivityTheory.ThKF
variable {n d : ℕ} {X X₂ : Spc F E n} {W W₂ : Spc F E d} {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}
namespace PositivityTheory.ThKEnd.Grp
theorem _root_.solution (hA : ArchOp) (hM : CartanMove) (hp : IsPair B M χX χW om r s r' s') (hp₂ : IsPair B (reM X₂ W₂ M) χX χW om r s r' s')
    {h : UA σ W.J} (hh : h ∈ UAt σ W (evI F))
    (hθ : ∀ w, (mat h).map (piInf (B.emb w)) * W₂.θ w = W.θ w * (mat h).map (piInf (B.emb w))) :
    ∃ g : UA σ X.J, ∀ Φ ∈ PolData B M, om (g, h⁻¹) Φ ∈ PolData B (reM X₂ W₂ M) := by
  obtain ⟨g, hg, -, hT⟩ := hM F E σ B n d X W M χX χW om r s r' s' hp X₂ W₂ (reM X₂ W₂ M) rfl hp₂ h hh hθ
  obtain ⟨T, h1, -⟩ := hA F E σ B n d X W M χX χW om r s r' s' hp g hg h hh
  refine ⟨g⁻¹, fun Φ hΦ => (Submodule.span_le (p := (PolData B (reM X₂ W₂ M)).comap (om (g⁻¹, h⁻¹)))).2 ?_ hΦ⟩
  rintro _ ⟨f, hf, φ, h2, h3, rfl⟩
  rw [← hT T h1] at hf
  obtain ⟨f₂, h4, rfl⟩ := hf
  obtain ⟨ψ, h5, h6⟩ := pure_eq_pureA hp.good φ h2 h3
  refine Submodule.subset_span ⟨f₂, h4, φ, h2, h3, ?_⟩
  rw [h6, h6]
  change om _ (pureA F (T f₂) ψ) = _
  rw [← h1.1 f₂ ψ h5, ← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, inv_mul_cancel, inv_mul_cancel, ← Prod.one_eq_mk, map_one,
    Module.End.one_apply]
end PositivityTheory.ThKEnd.Grp
