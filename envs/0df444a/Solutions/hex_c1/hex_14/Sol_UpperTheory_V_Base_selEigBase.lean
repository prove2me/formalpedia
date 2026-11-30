-- Prove2me | solution 1 for UpperTheory.V.Base.selEigBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:59:01.538429+00:00
-- url     : https://prove2.me/submissions/bc4224a1-28a2-4d9b-bdf6-61af00c4875e

import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_RestrictionMemInvariantH1
import Definitions.hex_40.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_SelTwist
import Definitions.hex_ca.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_SelUnit
import Definitions.hex_71.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_SelEigBase
import Theorems.hex_13.hex_b3.Thm_UpperTheory_V_Base_selTwist
import Theorems.hex_ab.hex_75.Thm_UpperTheory_V_Base_selUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal UpperTheory.V.Base
namespace UpperTheory.V.Base
theorem _root_.solution :
    ∀ (R G M : Type) [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M]
      [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [DiscreteTopology M] (ρ : Representation R G M) (ρ' : Representation R G M) (θ : G →* Rˣ), (∀ g m, ρ g m = ((θ g : Rˣ) : R) • ρ' g m) → ContAction ρ' →
      ∀ (U W : Subgroup G) [U.Normal], U ≤ W → (∀ u ∈ U, θ u = 1) → IsOpen (U.subgroupOf W : Set W) → IsUnit (U.relIndex W : R) →
      ∀ (𝒟 : Set (Subgroup G)) (h𝒟 : ConjStable 𝒟), Module.length R (selEig ρ U h𝒟 W (θ.comp W.subtype)) = Module.length R (LocSel ρ' W 𝒟) := by
  intro R G M _ _ _ _ _ _ _ _ _ _ ρ ρ' θ hρ hc U W _ hUW hθ ho hu 𝒟 h𝒟
  have h1 := (selTwist R G M ρ ρ' θ hρ U hθ 𝒟 h𝒟).2 W 1
  obtain ⟨hi, hr⟩ := selUnit R G M ρ' hc U W hUW ho hu 𝒟 h𝒟
  have e : θ.comp W.subtype * (1 : W →* Rˣ) = θ.comp W.subtype := mul_one _
  rw [e] at h1
  rw [h1, ← hr]
  exact (LinearEquiv.ofInjective _ hi).length_eq.symm
end UpperTheory.V.Base
