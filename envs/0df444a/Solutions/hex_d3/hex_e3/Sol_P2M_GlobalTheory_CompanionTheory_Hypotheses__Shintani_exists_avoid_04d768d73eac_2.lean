-- Prove2me | solution 2 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_avoid_04d768d73eac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:37.230278+00:00
-- url     : https://prove2.me/submissions/75c6748a-35c0-45da-866a-50769bd6535e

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
import Theorems.hex_dc.hex_7b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_avoid_one_acaa54f319e5
import Theorems.hex_c3.hex_c2.Thm_GlobalTheory_T_exists_shintani_cone_domain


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
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
theorem _root_.solution (𝔣 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥) (S : Finset (Ideal (𝓞 F))) (hS : ∀ a ∈ S, CoprimeTo F 𝔣 a) :
    ∃ W : Finset (𝓞 F), (∀ x ∈ W, x ≠ 0) ∧
      (∀ c : S, ∀ s : ℂ, 1 < s.re → Summable (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1} =>
        ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s))) ∧
      ∀ 𝔠 : Ideal (𝓞 F), 𝔠.IsPrime → (Ideal.absNorm 𝔠).Prime → (∀ x ∈ W, x ∉ 𝔠) → ∀ c : S,
        ∃ T : ℂ → ℂ, Differentiable ℂ T ∧
          (∀ s : ℂ, 1 < s.re → HasSum (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1} =>
            (classWeight (Ideal.absNorm 𝔠) 𝔠 I.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) (T s)) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ q : ℚ, T (1 - (k : ℂ)) = (q : ℂ) := by
  classical
  obtain ⟨ι, _, r, v, hv⟩ := GlobalTheory.T.exists_shintani_cone_domain F 𝔣 h𝔣
  have h := fun c : S => exists_avoid_one F 𝔣 c.1 h𝔣 (hS _ c.2) ι r v hv
  choose W hW0 hWs hWt using h
  refine ⟨Finset.univ.biUnion W, ?_, hWs, fun 𝔠 hpr hl hav c => hWt c 𝔠 hpr hl fun x hx => hav x ?_⟩
  · intro x hx
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 hx
    exact hW0 c x hc
  · exact Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hx⟩
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
