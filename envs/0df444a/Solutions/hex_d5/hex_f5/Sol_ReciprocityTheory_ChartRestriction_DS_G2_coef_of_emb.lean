-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.coef_of_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:55:18.341598+00:00
-- url     : https://prove2.me/submissions/b8d141f7-39ae-49df-af7c-1e14c1dfb8a8

import Definitions.hex_60.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HidaSetting
import Definitions.hex_34.hex_88.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_CoefBTensSubKStable
import Definitions.hex_c1.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefETensGrpMul
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_2f.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_CoefOfEmb
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_26.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_G2_coefB_ofSum_exists
import Theorems.hex_f1.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_G2_coefB_toSum_exists
import Theorems.hex_15.hex_b4.Thm_ReciprocityTheory_ChartRestriction_DS_coefE_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution (dual : Bool) {lam lam' : Fin n → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
    (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    {V : Submodule ℂ D} (hgap : StdGap ε lam) (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) {V' : Submodule ℂ D} (hgap' : StdGap ε lam') (hV' : IsKIrrHW ε E (lowK ε lam') V')
    (hc' : ∀ v ∈ V', casimir E v = (casVal lam' : ℂ) • v)
    (hVK' : ∀ k ∈ Kset ε, ∀ v ∈ V', ∃ w ∈ V', (w : H) = σ k v)
    {ι : D →ₗ[ℂ] (Fin n → D)} (hι : IsGKEmb dual ε σ E (genSub E V) (genSub E V') ι) :
    (∀ f ∈ tensSub (genSub E V), ∀ x' ∈ genSub E V', ∃ z ∈ genSub E V', ∀ g ∈ UJset ε,
      ∑ c, inner ℂ ((f c : D) : H) (tensGrp dual σ g (fun d => ((ι x' d : D) : H)) c) =
        inner ℂ ((z : D) : H) (σ g ((x' : D) : H))) ∧
    ∀ z ∈ genSub E V', ∀ x' ∈ genSub E V', ∃ f ∈ tensSub (genSub E V), ∀ g ∈ UJset ε,
      inner ℂ ((z : D) : H) (σ g ((x' : D) : H)) =
        ∑ c, inner ℂ ((f c : D) : H) (tensGrp dual σ g (fun d => ((ι x' d : D) : H)) c) := by
  have hVf := hV.1
  have hVst := hV.2.1
  have hV'f := hV'.1
  have hV'st := hV'.2.1
  have hTG : ∀ g : Matrix (Fin n) (Fin n) ℂ, ∀ w : Fin n → H,
      tensGrp dual σ g w = coefTG dual σ g w := by
    intro g w
    cases dual <;> rfl
  have hιE : ∀ a b, ∀ x ∈ genSub E V', ι (E a b x) = tensF dual E a b (ι x) :=
    hι.2.2.1
  have key : ∀ f ∈ tensSub (genSub E V), ∀ z ∈ genSub E V',
      (∀ y ∈ genSub E V', inner ℂ z y = ∑ c, inner ℂ (f c) (ι y c)) →
      ∀ x' ∈ genSub E V', ∀ g ∈ UJset ε,
        ∑ c, inner ℂ ((f c : D) : H) (tensGrp dual σ g (fun d => ((ι x' d : D) : H)) c) =
          inner ℂ ((z : D) : H) (σ g ((x' : D) : H)) := by
    intro f _ z _ hz x' hx' g hg
    rw [hTG]
    exact coefE_all dual hσ hD hVf hVst hc hV'f hV'st hc' hι.1 hιE f z hz g hg x' hx'
  refine ⟨fun f hf x' hx' => ?_, fun z hz x' hx' => ?_⟩
  · obtain ⟨z, hzm, hz⟩ :=
      ReciprocityTheory.ChartRestriction.DS.G2.coefB_toSum_exists dual hσ hD hVf hVst hgap' hV' hc' hι f hf
    exact ⟨z, hzm, key f hf z hzm hz x' hx'⟩
  · obtain ⟨f, hf, hzf⟩ :=
      ReciprocityTheory.ChartRestriction.DS.G2.coefB_ofSum_exists dual hσ hD hgap' hV' hc' hι z hz
    exact ⟨f, hf, fun g hg => (key f hf z hz hzf x' hx' g hg).symm⟩
end ReciprocityTheory.ChartRestriction.DS.G2
