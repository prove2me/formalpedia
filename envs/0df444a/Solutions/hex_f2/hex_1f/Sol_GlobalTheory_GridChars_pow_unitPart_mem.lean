-- Prove2me | solution 1 for GlobalTheory.GridChars.pow_unitPart_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:33:12.356479+00:00
-- url     : https://prove2.me/submissions/23801fc9-a379-4ea0-aab4-cbb9ca3af252

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_54.hex_e7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_ResidueEisenstein
import Definitions.hex_8c.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_WAddOneLtOfDvd
import Definitions.hex_27.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeOfMemChiGridBadPlaces
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GridChars
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Chr.AntiExist GlobalTheory.ModelChar
variable {L : Type} [Field L] [NumberField L]
variable (v : HeightOneSpectrum (𝓞 L))
namespace GlobalTheory.GridChars
theorem _root_.solution (x : (v.adicCompletion L)ˣ) :
    unitPart v x ^ (Nat.card (𝓞 L ⧸ v.asIdeal) - 1) ∈ oneUnits v := by
  haveI : Finite (𝓞 L ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  haveI := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  rw [← map_pow]
  set y := x ^ (Nat.card (𝓞 L ⧸ v.asIdeal) - 1) with hy
  have h1 : resPart v y = 1 := by
    have : (resPart v).toHomUnits y = 1 := by
      rw [hy, map_pow, ← Nat.card_units]
      exact pow_card_eq_one'
    exact congrArg Units.val this
  have h2 := (exists_unitPart_approx v y).choose_spec
  have h3 : Ideal.Quotient.mk v.asIdeal (exists_unitPart_approx v y).choose = Ideal.Quotient.mk v.asIdeal 1 := h1
  rw [Ideal.Quotient.eq, ← tame_valued_lt_one_iff, map_sub, map_one] at h3
  show Valued.v ((unitPart v y : v.adicCompletion L) - 1) < 1
  have := Valuation.map_add_lt _ h2 h3
  rwa [sub_add_sub_cancel] at this
end GlobalTheory.GridChars
