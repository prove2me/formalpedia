-- Prove2me | solution 1 for GlobalTheory.St.G.PsiLoc.exists_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:01.535364+00:00
-- url     : https://prove2.me/submissions/b9169e87-1b27-46b9-af44-5ff69186dbfc

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_7a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardAdditiveCharacterLocalNeOneSplitPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.PsiLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.St.G.PsiLoc
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {p q : ℕ} (hpq : p.Coprime q) (hv : (p : 𝓞 F) ∈ v.asIdeal) :
    ∃ u ∈ intV E v, (q : E ⊗[F] v.adicCompletion F) * u = 1 := by
  have hq : (q : 𝓞 F) ∉ v.asIdeal := by
    intro hq
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hpq
    apply v.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : (a : 𝓞 F) * p + (b : 𝓞 F) * q = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 F) hab
    rw [← h1]
    exact add_mem (Ideal.mul_mem_left _ _ hv) (Ideal.mul_mem_left _ _ hq)
  have hval : Valued.v (q : v.adicCompletion F) = 1 := by
    have hc : ∀ n : ℕ, ((n : F) : v.adicCompletion F) = (n : v.adicCompletion F) := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero, Nat.cast_zero, HeightOneSpectrum.adicCompletion.coe_zero]
      | succ n ih =>
        rw [Nat.cast_succ, Nat.cast_succ, ← ih, HeightOneSpectrum.adicCompletion.coe_add,
          HeightOneSpectrum.adicCompletion.coe_one]
    rw [← hc q, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      ← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff]
    exact hq
  have hq0 : (q : v.adicCompletion F) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hval; exact zero_ne_one hval
  refine ⟨(1 : E) ⊗ₜ[F] (q : v.adicCompletion F)⁻¹, ?_, ?_⟩
  · apply Subring.subset_closure
    refine Or.inr ⟨⟨_, ?_⟩, rfl⟩
    change Valued.v ((q : v.adicCompletion F)⁻¹) ≤ 1
    rw [map_inv₀, hval, inv_one]
  · rw [Algebra.TensorProduct.natCast_def', Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_inv_cancel₀ hq0, Algebra.TensorProduct.one_def]
end GlobalTheory.St.G.PsiLoc
