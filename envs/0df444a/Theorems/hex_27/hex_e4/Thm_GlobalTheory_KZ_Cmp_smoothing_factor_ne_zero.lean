-- Prove2me | Theorems.hex_27.hex_e4.Thm_GlobalTheory_KZ_Cmp_smoothing_factor_ne_zero
-- name    : GlobalTheory.KZ.Cmp.smoothing_factor_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T17:32:21.977515+00:00
-- url     : https://prove2.me/theorems/27e40142-181f-5df1-a9cb-96df80179d41
-- title:
--   Cmp: smoothing factor ne zero
-- statement:
--   The Cmp construction uses the smoothing factor ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonvanishingTransferCharacterSumsPowerSeries.lean#L183-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonvanishingTransferCharacterSumsPowerSeries.lean#L183-L193

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_45.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesEqOfCongruentValuesAtPrimitiveRootsStatement
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_78.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TruncatedShiftedSeriesEqIntegralPolyCombinationStatement
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterTwistedSumCongrGaussSumDiracStatement
import Definitions.hex_f2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AmiceRiemannSumCongrDiracCoefficientsStatement
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerDecompositionDirichletTwistedPowerStatement
import Definitions.hex_86.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveCharacterTwistStatement
import Definitions.hex_1b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormGaussSumModPrimePowerLeHalfPowerStatement
import Definitions.hex_3a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussSumModPrimePowerMulInvEqPrimePowStatement
import Definitions.hex_b2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonvanishingTransferCharacterSumsPowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries GlobalTheory.KZ.Cmp
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.Cmp

theorem GlobalTheory.KZ.Cmp.smoothing_factor_ne_zero : ∀ (l : ℕ) [Fact l.Prime] (φ : DirichletCharacter (Qbar l) l) (c₀ e : ℕ), 2 ≤ c₀ → ¬ l ∣ c₀ → 1 - (c₀ : Qbar l) * ((c₀ : Qbar l) ^ e * φ (c₀ : ZMod l)) ≠ 0 := by sorry
