-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.coef_of_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:31:43.419847+00:00
-- url     : https://prove2.me/submissions/7383a255-4a83-40ce-ac88-a05326887b23

import Definitions.hex_60.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HidaSetting
import Definitions.hex_c6.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefBTensSubKStable
import Definitions.hex_c1.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefETensGrpMul
import Definitions.hex_82.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefOfEmb
import Theorems.hex_1e.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_coefB_ofSum_exists
import Theorems.hex_e3.hex_7b.Thm_ReciprocityTheory_ChartRestriction_DS_coefB_toSum_exists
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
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
  have hVf : FiniteDimensional ℂ V := hV.1
  have hVk : IsKStableSub ε E V := hV.2.1
  have hV'f : FiniteDimensional ℂ V' := hV'.1
  have hV'k : IsKStableSub ε E V' := hV'.2.1

  have hT : ∀ (g : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → H),
      tensGrp dual σ g u = coefTG dual σ g u := by
    intro g u
    funext c
    cases dual <;> rfl
  refine ⟨?_, ?_⟩
  · intro f hf x' hx'
    obtain ⟨z, hz, hzy⟩ := coefB_toSum_exists dual hσ hD hVf hVk hgap' hV' hc' hι f hf
    refine ⟨z, hz, fun g hg => ?_⟩
    have hq := coefE_all dual hσ hD hVf hVk hc hV'f hV'k hc' hι.1 hι.2.2.1 f z hzy g hg x' hx'
    rw [hT]
    exact hq
  · intro z hz x' hx'
    obtain ⟨f, hf, hfy⟩ := coefB_ofSum_exists dual hσ hD hgap' hV' hc' hι z hz
    refine ⟨f, hf, fun g hg => ?_⟩
    have hq := coefE_all dual hσ hD hVf hVk hc hV'f hV'k hc' hι.1 hι.2.2.1 f z hfy g hg x' hx'
    rw [hT]
    exact hq.symm
end ReciprocityTheory.ChartRestriction.DS
