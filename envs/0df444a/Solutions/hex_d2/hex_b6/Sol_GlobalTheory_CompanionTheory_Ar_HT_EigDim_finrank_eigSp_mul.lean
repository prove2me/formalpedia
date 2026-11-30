-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.EigDim.finrank_eigSp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:43:08.6454+00:00
-- url     : https://prove2.me/submissions/2c38d5d4-70d4-48ed-b54f-737ca687743f

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_03.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumEmbeddingDualInt
import Theorems.hex_c1.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_HT_EigDim_trace_eigProj
import Theorems.hex_7a.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_HT_EigDim_sum_eigProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.EigDim
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatBasic
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
  {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.Ar.HT.EigDim
theorem _root_.solution :
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (V : Type) [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (E : Type) [Field E] [NumberField E] (ρ : 𝓞 E →+* Module.End K V),
      (∀ a : 𝓞 E, ∃ n : ℤ, LinearMap.trace K V (ρ a) = (n : K)) →
      ∀ σ : E →+* K, Module.finrank K (GlobalTheory.CompanionTheory.Ar.HT.eigSp ρ σ) * Module.finrank ℚ E =
        Module.finrank K V := by
  intro K _ _ _ V _ _ _ E _ _ ρ htr σ
  choose m hm using fun k => htr (RingOfIntegers.basis E k)
  set l : E := ∑ k, (m k : E) * dualInt E k with hl
  have h1 : ∀ τ : E →+* K, (finrank K (eigSp ρ τ) : K) = τ l := by
    intro τ
    rw [← trace_eigProj, hl, map_sum]
    unfold eigProj
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hm, map_mul, map_intCast, smul_eq_mul, mul_comm]
  have h2 : ∀ τ : E →+* K, (finrank K (eigSp ρ τ) : E) = l := fun τ =>
    τ.injective (by rw [map_natCast, h1])
  have h3 : ∀ τ : E →+* K, finrank K (eigSp ρ τ) = finrank K (eigSp ρ σ) := fun τ =>
    Nat.cast_injective ((h2 τ).trans (h2 σ).symm)
  have h4 : (finrank K V : K) = ∑ τ : E →+* K, (finrank K (eigSp ρ τ) : K) := by
    rw [← LinearMap.trace_one, ← sum_eigProj ρ, map_sum]
    exact Finset.sum_congr rfl fun τ _ => trace_eigProj ρ τ
  simp_rw [h3] at h4
  rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul] at h4
  have h5 : finrank K V = finrank ℚ E * finrank K (eigSp ρ σ) := by exact_mod_cast h4
  rw [h5, mul_comm]
end GlobalTheory.CompanionTheory.Ar.HT.EigDim
