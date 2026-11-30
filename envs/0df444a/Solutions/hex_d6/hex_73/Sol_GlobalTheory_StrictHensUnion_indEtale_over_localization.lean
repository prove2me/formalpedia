-- Prove2me | solution 1 for GlobalTheory.StrictHensUnion.indEtale_over_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:12:14.06636+00:00
-- url     : https://prove2.me/submissions/6da1fece-8547-4086-be6b-6c062d4c0ca3

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.StrictHensUnion
open CategoryTheory
namespace GlobalTheory.StrictHensUnion
theorem _root_.solution : ∀ (R L S : Type) [CommRing R] [CommRing L] [CommRing S] [Algebra R L] [Algebra R S] [Algebra L S] [IsScalarTower R L S] (N : Submonoid R) [IsLocalization N L], GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap R S) → GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap L S) := by
  intro R L S _ _ _ _ _ _ _ N _ hR
  haveI : IsLocalization (Algebra.algebraMapSubmonoid S N) S := by
    refine IsLocalization.self ?_
    rintro _ ⟨n, hn, rfl⟩
    rw [IsScalarTower.algebraMap_apply R L S]
    exact (IsLocalization.map_units L (⟨n, hn⟩ : N)).map (algebraMap L S)
  haveI : Algebra.IsPushout R S L S := Algebra.isPushout_of_isLocalization N L S S
  haveI : Algebra.IsPushout R L S S := this.symm
  have sq := CommRingCat.isPushout_of_isPushout R L S S
  have : (RingHom.toMorphismProperty @RingHom.Etale).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2 RingHom.Etale.isStableUnderBaseChange
  exact MorphismProperty.of_isPushout (P := MorphismProperty.ind.{0} (RingHom.toMorphismProperty @RingHom.Etale)) sq hR
end GlobalTheory.StrictHensUnion
