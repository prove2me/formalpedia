-- Prove2me | solution 1 for PositivityTheory.ThKEst.dom_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:35:42.817847+00:00
-- url     : https://prove2.me/submissions/23988fd8-409c-4e9c-bd3f-c8094df5c77a

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Definitions.hex_d7.hex_b2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_DomContinuous
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_c1.hex_73.Thm_PositivityTheory_ThKEst_pureA_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}
namespace PositivityTheory.ThKEst
theorem _root_.solution (hB : ThetaBasic) (hT : GrpTop) (hE : EpsOf) (hp : IsPair B M χX χW om r s r' s') {𝓕}
    (hD : Dom M om 𝓕) {φ} (hφ : φ ∈ 𝓕) (hsb : φ ∈ SB _) (f : SInf F (Fin n × Fin d)) :
    Continuous (M.I om (pureA F f φ)) := by
  haveI : BorelSpace (UA σ X.J) := ⟨rfl⟩
  obtain ⟨hJ', -, -⟩ := hE F E σ B hp.base d W r' s' (Or.inr hp.skew)
  obtain ⟨i1, i2, -, -, -, -, -, hb⟩ := hT F E σ hp.base.cm d W.J hJ'
  obtain ⟨p, k, G, -, hG, hfin, hbd⟩ := hD φ hφ
  have hc := ((hB F E σ B n d X W M χX χW om r s r' s' hp).1 _ (pureA_mem f hsb)).1
  haveI : FirstCountableTopology (UA σ W.J) := @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ i2
  refine continuous_iff_continuousAt.2 fun h₀ => ?_
  obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds h₀
  obtain ⟨C, hC⟩ := hb K hK
  have hpf : 0 ≤ p f := apply_nonneg p f
  refine continuousAt_of_dominated (bound := fun g => p f * (C : ℝ) ^ k * (G g).toReal)
    (Eventually.of_forall fun h => (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) ?_
    ((integrable_toReal_of_lintegral_ne_top hG.aemeasurable hfin.ne).const_mul _)
    (Eventually.of_forall fun g => (hc.comp (continuous_const.prodMk continuous_id)).continuousAt)
  filter_upwards [hK0] with h hh
  filter_upwards [ae_lt_top hG hfin.ne] with g hg
  have e := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.ne) (hbd f g h)
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at e
  refine e.trans ?_
  have : (ht h : ℝ) ≤ C := hC h hh
  gcongr
end PositivityTheory.ThKEst
