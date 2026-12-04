-- Prove2me | solution 1 for GlobalTheory.UnitaryHeckeBaseChange.valued_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:01:43.622755+00:00
-- url     : https://prove2.me/submissions/7a706e66-3ecc-4a46-a090-8da5a64ad108

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6e.hex_78.Thm_Formalism_UG_P_levelaf_valued_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryHeckeBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.UnitaryHeckeBaseChange
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) :
    Valued.v (algebraMap E (P.adicCompletion E) r) = WithZero.exp (-1 : ℤ) ↔
      r ∈ P.asIdeal ∧ r ∉ P.asIdeal ^ 2 := by
  rw [Formalism.UG.P.levelaf_valued_algebraMap, show P.valuation E (r : E) = P.intValuation r from
    P.valuation_of_algebraMap r, ← P.intValuation_le_pow_iff_mem r 2]
  have h1 := P.intValuation_le_pow_iff_mem r 1
  rw [pow_one] at h1
  rw [← h1]
  by_cases h0 : P.intValuation r = 0
  · rw [h0]
    exact iff_of_false WithZero.exp_ne_zero.symm fun h => h.2 zero_le'
  · rw [← WithZero.exp_log h0, WithZero.exp_le_exp, WithZero.exp_le_exp, WithZero.exp_inj]
    omega
end GlobalTheory.UnitaryHeckeBaseChange
