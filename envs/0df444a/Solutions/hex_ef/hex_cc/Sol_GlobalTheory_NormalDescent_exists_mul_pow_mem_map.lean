-- Prove2me | solution 1 for GlobalTheory.NormalDescent.exists_mul_pow_mem_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:08:45.595447+00:00
-- url     : https://prove2.me/submissions/3e3b02f1-5442-4a47-88cb-181bbb745490

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapNormCoeff
import Definitions.hex_4f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemBasicOpenOfMemBasicOpenNormCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormalDescent
open Polynomial TensorProduct
variable {A B : Type} [CommRing A] [CommRing B]
namespace GlobalTheory.NormalDescent
theorem _root_.solution (φ : A →+* B) (p : Ideal A) [p.IsPrime] (b : B)
    (h : ∀ Q : Ideal B, Q.IsPrime → Q.comap φ = p → b ∈ Q) :
    ∃ s ∉ p, ∃ n : ℕ, φ s * b ^ n ∈ p.map φ := by
  by_contra hne
  push Not at hne
  let T : Submonoid B := p.primeCompl.map φ ⊔ Submonoid.powers b
  have hdisj : Disjoint ((p.map φ : Ideal B) : Set B) (T : Set B) := by
    rw [Set.disjoint_left]
    intro x hxJ hxT
    obtain ⟨y, hy, z, hz, rfl⟩ := Submonoid.mem_sup.mp hxT
    obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.mp hy
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hz
    exact hne s (Ideal.mem_primeCompl_iff.mp hs) n hxJ
  obtain ⟨Q, hQ, hJQ, hQT⟩ := Ideal.exists_le_prime_disjoint (S := T) (disjoint := hdisj)
  have hcomap : Q.comap φ = p := by
    apply le_antisymm
    · intro a ha
      by_contra hap
      exact Set.disjoint_left.mp hQT (Ideal.mem_comap.mp ha)
        (Submonoid.mem_sup_left (Submonoid.mem_map_of_mem φ (Ideal.mem_primeCompl_iff.mpr hap)))
    · exact Ideal.map_le_iff_le_comap.mp hJQ
  exact Set.disjoint_left.mp hQT (h Q hQ hcomap) (Submonoid.mem_sup_right (Submonoid.mem_powers b))
end GlobalTheory.NormalDescent
