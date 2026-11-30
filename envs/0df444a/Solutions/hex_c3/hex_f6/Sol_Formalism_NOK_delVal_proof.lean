-- Prove2me | solution 1 for Formalism.NOK.delVal_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:09:39.350133+00:00
-- url     : https://prove2.me/submissions/850d21be-319c-4cf7-92b1-b8f9fa28d42a

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_93.hex_8f.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_FrobIterQModPrimeHolds
import Definitions.hex_ac.hex_70.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_FiniteCocyclesLeCocycles
import Definitions.hex_12.hex_cd.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_ContractBij
import Definitions.hex_42.hex_2c.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_CocycleComponentRelation
import Definitions.hex_95.hex_3e.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LenBound
import Definitions.hex_40.hex_2b.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LemmaS
import Definitions.hex_c5.hex_12.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_EulerCharacteristicHolds
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Definitions.hex_80.hex_a1.Def_Formalism_FrobeniusContraction_HighestWeightResidueAvoids
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_9b.hex_f8.Thm_Formalism_WindowSums_arc_ValProd
import Theorems.hex_ad.hex_be.Thm_Formalism_WindowSums_arc_ZpowVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.NOK
open PowerSeries
namespace Formalism.NOK
theorem _root_.solution : DelVal := by
  intro ℓ _ hℓ2 χ hχ r
  have hp : ℓ.Prime := Fact.out
  have hℓ1 : 1 ≤ ℓ - 1 := by have := hp.two_le; omega
  have hz := Formalism.WindowSums.arc_ZpowVal ℓ χ 1 le_rfl (fun h => absurd h hℓ2) (by exact_mod_cast hχ)
    ((ℓ - 1 : ℕ) : ℤ) (by exact_mod_cast (show ℓ - 1 ≠ 0 by omega))
  have hnd : ¬ ℓ ∣ ℓ - 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [zpow_natCast, padicValInt.of_nat, padicValNat.eq_zero_of_not_dvd hnd] at hz
  have hvp := (Formalism.WindowSums.arc_ValProd ℓ (χ ^ (ℓ - 1)) 1 le_rfl (fun h => absurd h hℓ2)
    (by rw [hz.2])).1 r
  have heq : ∀ y, ((χ ^ (ℓ - 1) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ y = (χ : ℤ_[ℓ]) ^ ((ℓ - 1) * y) := by
    intro y; rw [Units.val_pow_eq_pow_val, pow_mul]
  simp only [heq, mul_one] at hvp
  exact hvp
end Formalism.NOK
