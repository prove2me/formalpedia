-- Prove2me | solution 1 for GlobalTheory.HeckeInhabitant.idem_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:42:14.568156+00:00
-- url     : https://prove2.me/submissions/bdc15c2c-e5b1-44b1-a3c4-40ac3cc05383

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNontrivialHeckeChar
import Theorems.hex_a2.hex_df.Thm_GlobalTheory_HeckeInhabitant_cA_base
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeInhabitant
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HeckeInhabitant
theorem _root_.solution {σ : E →ₐ[F] E} {θ : AE F E →+* ℂ} (hθ : ∀ α, θ (algebraMap (AF F) (AE F E) (pairA F 0 α)) = 0)
    {P : HeightOneSpectrum (𝓞 E)} {e f : AE F E} (h : IsPrimeIdem σ P e f) : θ e = 0 ∧ θ (cA σ e) = 0 := by
  rcases h with ⟨⟨⟨h1, h2, v, ε, ⟨α, rfl, -⟩, h3⟩, -⟩, -⟩ | ⟨-, ⟨v, ε, ⟨α, rfl, -⟩, rfl⟩, -⟩
  · have a1 := congrArg θ h1
    have a2 := congrArg θ h2
    have a3 := congrArg θ h3
    rw [hθ, RingHom.map_add] at a3
    rw [RingHom.map_mul] at a1 a2
    rw [RingHom.map_zero] at a2
    have : θ e = 0 := by linear_combination θ e * a3 - a1 - a2
    exact ⟨this, by rw [this, zero_add] at a3; exact a3⟩
  · rw [cA_base]
    exact ⟨hθ α, hθ α⟩
end GlobalTheory.HeckeInhabitant
