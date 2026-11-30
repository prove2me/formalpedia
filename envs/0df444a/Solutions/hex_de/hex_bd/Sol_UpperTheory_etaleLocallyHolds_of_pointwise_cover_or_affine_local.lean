-- Prove2me | solution 1 for UpperTheory.etaleLocallyHolds_of_pointwise_cover_or_affine_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:48:02.129138+00:00
-- url     : https://prove2.me/submissions/c83c98e4-5edd-4adf-aa5c-6a8d990ea9d4

import Mathlib
import Definitions.hex_9c.hex_22.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_LocallyExactCech
import Definitions.hex_6d.hex_6e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyHoldsOfForallAndMonoAndInterAndPullback
import Definitions.hex_bf.hex_b0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleLocallyHoldsOfPointwiseCoverOrAffineLocal
import Theorems.hex_18.hex_8d.Thm_UpperTheory_locallyHolds_of_forall_and_mono_and_inter_and_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry Opposite UpperTheory.Et
private theorem UpperTheory.locally_of_etale_cover (U : Scheme.{0}) (P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop)
    (hP : ∀ (V W : Scheme.{0}) (g : V ⟶ U) (k : W ⟶ V), P V g → P W (k ≫ g))
    (h : ∀ x : U, ∃ (V : Scheme.{0}) (g : V ⟶ U), Etale g ∧ x ∈ Set.range g ∧ P V g) :
    LocT Scheme.etaleTopology U P := by
  choose V g hg hx hP' using h
  refine ⟨Sieve.ofArrows V g, ?_, ?_⟩
  · exact Precoverage.generate_mem_toGrothendieck
      ((Scheme.ofArrows_mem_precoverage_iff _).2 ⟨fun x => ⟨x, hx x⟩, hg⟩)
  · rintro W f ⟨Y, k, _, ⟨i⟩, rfl⟩
    exact hP _ _ _ _ (hP' i)
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite UpperTheory.Et
namespace UpperTheory
theorem _root_.solution :
    ∀ (U : Scheme.{0}) (P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop), (∀ (V W : Scheme.{0}) (g : V ⟶ U) (k : W ⟶ V), P V g → P W (k ≫ g)) →
    ((∀ x : U, ∃ (V : Scheme.{0}) (g : V ⟶ U), Etale g ∧ x ∈ Set.range g ∧ P V g) → LocT Scheme.etaleTopology U P) ∧
    ((∀ (A : CommRingCat.{0}) (g : Spec A ⟶ U), LocT Scheme.etaleTopology (Spec A) fun V k => P V (k ≫ g)) → LocT Scheme.etaleTopology U P) := by
  intro U P hP
  refine ⟨UpperTheory.locally_of_etale_cover U P hP, fun hA => ?_⟩
  obtain ⟨-, -, -, h4, h5, -⟩ := UpperTheory.locallyHolds_of_forall_and_mono_and_inter_and_pullback Scheme.etaleTopology
  apply h5
  apply UpperTheory.locally_of_etale_cover U _
  · intro V W g k hV
    simpa only [Category.assoc] using h4 V W k _ hV
  · intro x
    exact ⟨_, U.affineCover.f (U.affineCover.idx x), inferInstance,
      U.affineCover.covers x, hA _ _⟩
end UpperTheory
