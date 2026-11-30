-- Prove2me | Theorems.hex_07.hex_c4.Thm_UpperTheory_V_Base_selBaseEig
-- name    : UpperTheory.V.Base.selBaseEig
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:30:38.015326+00:00
-- url     : https://prove2.me/theorems/07c4c9df-4c99-4b9a-a403-140f9c9c795b
-- title:
--   Base: sel Base Eig
-- statement:
--   The Base construction uses the sel Base Eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/SelBaseEig.lean#L256-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/SelBaseEig.lean#L256-L328

import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_RestrictionMemInvariantH1
import Definitions.hex_87.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_SelBaseEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal UpperTheory.V.Base
set_option maxHeartbeats 800000
open UpperTheory.V.Base.SelmerBaseEigenCoordinates

theorem UpperTheory.V.Base.selBaseEig :
    ∀ (R G M : Type) [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M]
      [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [DiscreteTopology M] (ρ : Representation R G M) (O M' : Type) [CommRing O] [Algebra R O] [IsLocalRing R] [IsLocalRing O] [IsLocalHom (algebraMap R O)] [Module.Free R O]
      [Module.Finite R O] [AddCommGroup M'] [Module O M'] [Module R M'] [IsScalarTower R O M'] [TopologicalSpace M']
      [IsTopologicalAddGroup M'] [ContinuousConstSMul O M'] [DiscreteTopology M'] (ρ' : Representation O G M') (j : M →ₗ[R] M'),
      IsBaseChange O j → (∀ g m, j (ρ g m) = ρ' g (j m)) → ∀ (U : Subgroup G) [U.Normal] (𝒟 : Set (Subgroup G)) (h𝒟 : ConjStable 𝒟),
      (∀ (W : Subgroup G) (ψ : W →* Rˣ), Module.length O (selEig ρ' U h𝒟 W ((Units.map (algebraMap R O).toMonoidHom).comp ψ)) =
        Module.length R (selEig ρ U h𝒟 W ψ) * Module.length O (O ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R O))) ∧
      ∀ (g : G) (s : R), Module.length O (Module.End.eigenspace (selRep ρ' U h𝒟 g) (algebraMap R O s)) =
        Module.length R (Module.End.eigenspace (selRep ρ U h𝒟 g) s) * Module.length O (O ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R O)) := by sorry
