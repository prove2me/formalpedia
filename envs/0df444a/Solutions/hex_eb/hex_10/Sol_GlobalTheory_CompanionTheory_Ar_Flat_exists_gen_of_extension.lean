-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.exists_gen_of_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:42:52.358193+00:00
-- url     : https://prove2.me/submissions/6ba6f474-5a3c-4dc7-9c4c-6df35cf6c3ea

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_1b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSectionsStatement
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_3c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompare
import Theorems.hex_4d.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_finiteRing_sq_sub_mul_sq_eq_of_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat TensorProduct
set_option backward.isDefEq.respectTransparency false
open GlobalTheory.CompanionTheory.Ar.Flat.Descend
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) [CharZero Ω] (O : Type) [CommRing O] [IsDomain O] [Algebra O Ω] (s : X ⟶ Spec (CommRingCat.of O)) [IsNoetherianRing O] [IsProper s] (X' : Scheme.{0}) (Ω' : Type) [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (f : X' ⟶ X) (i : Ω →+* Ω') (C : Type) [Field C] [Algebra O C] [Algebra C Ω'] (s' : X' ⟶ Spec (CommRingCat.of C)), ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)) → Function.Injective (algebraMap O Ω) → Function.Injective (algebraMap O C) → IsPullback f s' s (Spec.map (CommRingCat.ofHom (algebraMap O C))) → ξ' ≫ s' = Spec.map (CommRingCat.ofHom (algebraMap C Ω')) → Dominates ξ' ξ f i → IsCptGen ξ → IsCptGen ξ' → ConstClosed O Ω → ∀ (L : Lat ξ Ω) (t' : Ω'), L.IsVBOn (genFibre O ξ) 1 ⊤ → (∀ p' : Cpt ξ', (L.pull ξ' f i.toAddMonoidHom).IsGenAt p' t') → ∃ (t : Ω) (c : C), (∀ p ∈ genFibre O ξ, L.IsGenAt p t) ∧ t' = algebraMap C Ω' c * i t := by
  intro X Ω _ ξ _ O _ _ _ s _ _ X' Ω' _ ξ' f i C _ _ _ s' h1 hO hOC hpb h2 hdom hg hg' hcc L t' hVB hgen
  haveI : FaithfulSMul O Ω := (faithfulSMul_iff_algebraMap_injective O Ω).2 hO
  haveI : FaithfulSMul O C := (faithfulSMul_iff_algebraMap_injective O C).2 hOC
  letI : Algebra (FractionRing O) Ω := FractionRing.liftAlgebra O Ω
  letI : Algebra (FractionRing O) C := FractionRing.liftAlgebra O C
  exact finiteRing_sq_sub_mul_sq_eq_of_card X Ω ξ O s X' Ω' ξ' f i C s' (FractionRing O) h1 hO hOC hpb h2 hdom hg hg' hcc L t' hVB hgen
end GlobalTheory.CompanionTheory.Ar.Flat
