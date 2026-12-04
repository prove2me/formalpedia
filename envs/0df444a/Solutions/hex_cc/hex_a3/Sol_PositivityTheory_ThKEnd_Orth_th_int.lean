-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Orth.th_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:50:15.47688+00:00
-- url     : https://prove2.me/submissions/92027746-0069-4511-9b2b-90af55881d4f

import Definitions.hex_e2.hex_c9.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_HodgeTateFromSandwich
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Definitions.hex_72.hex_2c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_RapidBound
import Theorems.hex_58.hex_6d.Thm_PositivityTheory_ThKEnd_Orth_finW
import Theorems.hex_ca.hex_b2.Thm_PositivityTheory_ThKEnd_Orth_th_bd
import Theorems.hex_86.hex_c5.Thm_PositivityTheory_ThKEnd_Orth_th_cont
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}
namespace PositivityTheory.ThKEnd.Orth
theorem _root_.solution (hB : ThetaBasic) (hE : EpsOf) (hV : FinVolU) (hp : IsPair B M χX χW om r s r' s') {μ : Measure (UA σ W.J)}
    {D : Set (UA σ W.J)} (hμ : μ.IsHaarMeasure) (hD : IsFundamentalDomain (ratU σ W.J) D μ) {f} (hf : IsRapid (Y := W) f) {Ψ}
    (hΨ : Ψ ∈ schA F _) (g) : Integrable (fun h => f h * star (theta om Ψ g h)) (μ.restrict D) := by
  haveI := finW hE hV hp hμ hD
  haveI : BorelSpace (UA σ W.J) := ⟨rfl⟩
  obtain ⟨K, hK⟩ := th_bd hB hp hf hΨ (ht g)
  exact .of_bound ((th_cont hB hp hf hΨ).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable K
    (.of_forall (hK g le_rfl))
end PositivityTheory.ThKEnd.Orth
