-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_avoid_one_acaa54f319e5
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:07:39.943271+00:00
-- url     : https://prove2.me/submissions/37fbdf4e-8bd3-4ee6-baf1-723166729761

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_95.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassGroupFiniteRepresentativesStatement
import Definitions.hex_a6.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsShintaniConeDomainStatement
import Definitions.hex_33.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrizationStatement
import Definitions.hex_c8.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuationBis
import Definitions.hex_2a.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifferenceStatement
import Definitions.hex_2c.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaRayClassSummableStatement
import Definitions.hex_6e.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsPrimeDegreeOneAvoidingStatement
import Definitions.hex_4b.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaMeromorphicFromTwistsStatement
import Definitions.hex_61.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassPrimeMultiplicationPermutationStatement
import Definitions.hex_7c.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaPrimeTwistSummableStatement
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Theorems.hex_dd.hex_27.Thm_GlobalTheory_T_abel_continuation
import Theorems.hex_4a.hex_32.Thm_GlobalTheory_T_partial_zeta_ray_class_summable
import Theorems.hex_ca.hex_72.Thm_GlobalTheory_T_partial_zeta_twisted_entire_difference
import Theorems.hex_fa.hex_fe.Thm_GlobalTheory_T_ray_class_cone_parametrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
theorem solution (𝔣 𝔞 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥) (h𝔞 : CoprimeTo F 𝔣 𝔞) (ι : Type) [Fintype ι] (r : ι → ℕ)
    (v : ∀ c, Fin (r c) → F) (hv : IsConeDomain 𝔣 r v) :
    ∃ W : Finset (𝓞 F), (∀ x ∈ W, x ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → Summable (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} =>
        ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s))) ∧
      ∀ 𝔠 : Ideal (𝓞 F), 𝔠.IsPrime → (Ideal.absNorm 𝔠).Prime → (∀ x ∈ W, x ∉ 𝔠) →
        ∃ T : ℂ → ℂ, Differentiable ℂ T ∧
          (∀ s : ℂ, 1 < s.re → HasSum (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} =>
            (classWeight (Ideal.absNorm 𝔠) 𝔠 I.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) (T s)) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ q : ℚ, T (1 - (k : ℂ)) = (q : ℂ) := by
  classical
  obtain ⟨𝔟, J, _, r', y, v', hP⟩ := GlobalTheory.T.ray_class_cone_parametrization F 𝔣 h𝔣 ι r v hv 𝔞 h𝔞
  refine ⟨Finset.univ.biUnion fun j : J => Finset.univ.image (v' j), ?_, GlobalTheory.T.partial_zeta_ray_class_summable F 𝔣 𝔞 𝔟 J r' y v' hP, ?_⟩
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨j, i, rfl⟩ := hx
    intro h0
    have hpos := (hP.2.2.1 j i).2
    obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have := hpos ((NumberField.InfinitePlace.mk φ).embedding_of_isReal (IsTotallyReal.isReal _))
    simp [h0] at this
  · intro 𝔠 hpr hl hav
    refine GlobalTheory.T.partial_zeta_twisted_entire_difference GlobalTheory.T.abel_continuation F 𝔣 𝔞 𝔟 𝔠 J r' y v' hP hpr hl fun j i hmem => ?_
    have hle : 𝔠 * 𝔟 ≤ 𝔠 := Ideal.mul_le_left
    refine hav (v' j i) ?_ (hle hmem)
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨j, i, rfl⟩
