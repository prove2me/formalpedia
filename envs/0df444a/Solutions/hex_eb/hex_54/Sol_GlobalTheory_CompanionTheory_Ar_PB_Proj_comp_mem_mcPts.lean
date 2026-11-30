-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Proj.comp_mem_mcPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:49:11.870246+00:00
-- url     : https://prove2.me/submissions/1a341437-8e9c-47f8-b326-a19e8d42757f

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Proj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.Proj
theorem _root_.solution {κ : K → K'} {v : (Σ k, ι k) → (Σ k, ι' k)} {P : Ideal (MRing ι)}
    {P' : Ideal (MRing ι')} (hb : IsBlockMap κ v) (hP : P ≤ imageZ v P')
    {z : (Σ k, ι' k) → ℂ} (hz : z ∈ mcPts P') : z ∘ v ∈ mcPts P := by
  obtain ⟨hκ, -, hblk, hsurj⟩ := hb
  refine ⟨fun k => ?_, fun f hf => ?_⟩
  · obtain ⟨i', hi'⟩ := hz.1 (κ k)
    obtain ⟨q, hq⟩ := hsurj ⟨κ k, i'⟩ ⟨k, rfl⟩
    have hk : q.1 = k := hκ (by rw [← hblk q, hq])
    subst hk
    refine ⟨q.2, ?_⟩
    change z (v q) ≠ 0
    rw [hq]
    exact hi'
  · have h1 : rename v f ∈ P' := hP hf
    have h2 := hz.2 _ h1
    rwa [map_rename, eval_rename] at h2
end GlobalTheory.CompanionTheory.Ar.PB.Proj
