-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitFL.unit_fundamental_lemma_nonintegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:00:37.589341+00:00
-- url     : https://prove2.me/submissions/58c190fb-d5d6-405c-bcec-e26884126691

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
import Theorems.hex_38.hex_9f.Thm_GlobalTheory_CompanionTheory_UnitFL_isUnitIntegral_of_incl
import Theorems.hex_8e.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_quotLIntegral_zero__57bb17bef3de
import Theorems.hex_f7.hex_04.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_of_notMem__dbe80c5b8bf4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]
namespace GlobalTheory.CompanionTheory.UnitFL
theorem _root_.solution (hD : D0a) (hL2 : L2) (hun : IsUnramifiedLoc k E) (σ : E ≃ₐ[k] E)
    (hgen : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) {n : ℕ}
    [MeasurableSpace (GL (Fin n) E)] [MeasurableSpace (GL (Fin n) k)]
    (μE : Measure (GL (Fin n) E)) (μk : Measure (GL (Fin n) k))
    (δ : GL (Fin n) E) (γ : GL (Fin n) k) (h : GL (Fin n) E)
    (μδ : Measure (twCent (sigmaGL σ) δ)) (μγ : Measure (Subgroup.centralizer {γ}))
    (hN : normGL σ δ = h * incl γ * h⁻¹) (hγ : ¬ IsUnitIntegral γ) :
    twOrbIntegral (sigmaGL σ) μE δ μδ (unitFn E) = orbIntegral μk γ μγ (unitFn k) := by
  obtain ⟨-, hO, -⟩ := hD k E hun σ hgen
  have zk : ∀ g : GL (Fin n) k, unitFn (n := Fin n) k (g⁻¹ * γ * g) = 0 := fun g =>
    unitFn_of_notMem' (fun hg => hγ (hL2.1 k n γ ⟨g, hg⟩))
  have zE : ∀ g : GL (Fin n) E, unitFn (n := Fin n) E (twConj (sigmaGL σ) g δ) = 0 := fun g =>
    unitFn_of_notMem' (fun hg => hγ (by
      have h1 := hL2.2 k E hun σ hgen n δ g hg
      rw [hN] at h1
      have h2 : IsUnitIntegral (incl γ : GL (Fin n) E) :=
        hL2.1 E n _ ⟨h⁻¹ * g, by convert h1 using 1; group⟩
      exact isUnitIntegral_of_incl hO γ h2))
  rw [twOrbIntegral, orbIntegral, quotLIntegral_zero' _ _ _ _ zE, quotLIntegral_zero' _ _ _ _ zk]
end GlobalTheory.CompanionTheory.UnitFL
