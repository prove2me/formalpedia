-- Prove2me | solution 1 for GlobalTheory.St.G.InkLoc.unit_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:40:20.837049+00:00
-- url     : https://prove2.me/submissions/ec960946-8074-48f4-ab3c-53d4836ce952

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_9a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlace
import Definitions.hex_d1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlace
import Definitions.hex_8f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open Formalism.UG.P
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.InkLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.St.G.InkLoc
theorem _root_.solution (w : HeightOneSpectrum (𝓞 F)) (g : ℕ) (hg : (g : 𝓞 F) ∉ w.asIdeal) :
    algebraMap F (E ⊗[F] w.adicCompletion F) ((g : F)⁻¹) ∈ intV E w := by
  have h2 : w.valuation F (g : F) = 1 := by
    have h3 : algebraMap (𝓞 F) F (g : 𝓞 F) = (g : F) := map_natCast _ g
    rw [← h3, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
    exact hg
  have hw : algebraMap F (w.adicCompletion F) ((g : F)⁻¹) ∈ w.adicCompletionIntegers F := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
    have h1 : Valued.v (algebraMap F (w.adicCompletion F) ((g : F)⁻¹)) = w.valuation F ((g : F)⁻¹) :=
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
    rw [h1, map_inv₀, h2, inv_one]
  rw [Algebra.TensorProduct.algebraMap_apply']
  exact Subring.subset_closure (Or.inr ⟨⟨_, hw⟩, rfl⟩)
end GlobalTheory.St.G.InkLoc
