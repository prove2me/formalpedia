-- Prove2me | solution 1 for GlobalTheory.EtC.CechDescHInv.spec_integral_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:19:48.921147+00:00
-- url     : https://prove2.me/submissions/da4eb5af-9380-46ad-a8b0-3de9f8927028

import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_8e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSurjectionCechDescentTateTwist
import Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelwiseEquivalenceIsEquivalenceStatement
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicPropertiesStatement
import Definitions.hex_c7.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PiTensorLiftCompSingle
import Definitions.hex_f1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYonedaStatement
import Definitions.hex_ad.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvarianceCechDescentIntegral
import Theorems.hex_26.hex_45.Thm_GlobalTheory_EtC_FreeHom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CechDescHInv
namespace GlobalTheory.EtC.CechDescHInv
theorem _root_.solution (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (hi : φ.IsIntegral)
    (hk : RingHom.ker φ ≤ nilradical A) :
    IsIntegralHom (Spec.map (CommRingCat.ofHom φ)) ∧ Surjective (Spec.map (CommRingCat.ofHom φ)) := by
  refine ⟨IsIntegralHom.SpecMap_iff.2 hi, ⟨fun (x : PrimeSpectrum A) => ?_⟩⟩
  letI := φ.toAlgebra
  haveI : Algebra.IsIntegral A B := ⟨hi⟩
  have hle : (⊥ : Ideal B).comap (algebraMap A B) ≤ x.asIdeal := by
    rw [← RingHom.ker_eq_comap_bot]
    exact hk.trans (nilradical_le_prime x.asIdeal)
  obtain ⟨Q, -, hQ, hQx⟩ := Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal ⊥ hle
  have : x ∈ Set.range (PrimeSpectrum.comap φ) := ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQx⟩
  exact this
end GlobalTheory.EtC.CechDescHInv
