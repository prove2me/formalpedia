-- Prove2me | Theorems.hex_24.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_phi_K
-- name    : ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.phi_K
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:31:38.908701+00:00
-- url     : https://prove2.me/theorems/24253dc5-80ed-54f2-90be-9f397330844e
-- title:
--   KType Isomorphism: phi K
-- statement:
--   The KType Isomorphism construction uses the phi K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsEquivB.lean#L218-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsEquivB.lean#L218-L259

import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_60.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueA
import Definitions.hex_95.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Taylor
import Definitions.hex_f6.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
open Formalism.REAL
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)} {D₂ : Submodule ℂ H₂} {E₂ : Fin n → Fin n → Module.End ℂ D₂}

theorem ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.phi_K (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {V : Submodule ℂ D}
    (hVf : FiniteDimensional ℂ V) (hst : IsKStableSub ε E V)
    (hσ₂ : IsURepOn (UJset ε) σ₂) (hD₂ : IsDerivedOn ε σ₂ D₂ E₂) {V₂ : Submodule ℂ D₂}
    (hVf₂ : FiniteDimensional ℂ V₂) (hst₂ : IsKStableSub ε E₂ V₂) (φ : V →ₗ[ℂ] V₂)
    (hcomm : ∀ a b, ε a = ε b → ∀ v, φ (resE E V hst a b v) = resE E₂ V₂ hst₂ a b (φ v)) :
    ∀ k ∈ Kset ε, ∀ (v : V) (w : V), ((w : D) : H) = σ k ((v : D) : H) →
      (((φ w : V₂) : D₂) : H₂) = σ₂ k (((φ v : V₂) : D₂) : H₂) := by sorry
