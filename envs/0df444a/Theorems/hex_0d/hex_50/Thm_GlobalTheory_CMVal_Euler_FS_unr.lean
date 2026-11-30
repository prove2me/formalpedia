-- Prove2me | Theorems.hex_0d.hex_50.Thm_GlobalTheory_CMVal_Euler_FS_unr
-- name    : GlobalTheory.CMVal.Euler.FS_unr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:36:09.473238+00:00
-- url     : https://prove2.me/theorems/0d509b94-c484-5ac3-8328-41ec9f8e7ab5
-- title:
--   Euler: FS unr
-- statement:
--   The Euler construction uses the FS unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumIntegralIdelesEulerProduct.lean#L186-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumIntegralIdelesEulerProduct.lean#L186-L217

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_0a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallLocInShift
import Definitions.hex_61.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsInCMFieldTwoPrimesDegreeOneStatement
import Definitions.hex_b1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderOfLocalCongruenceSplitStatement
import Definitions.hex_36.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCosetsUnitIdelesCompletedOrderStatement
import Definitions.hex_5f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSectionIntegralFiniteIdeleUpToUnitsStatement
import Definitions.hex_a7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitRepresentativesSplitPrimeStatement
import Definitions.hex_6c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserSplitPlaceCmOrderNonunitStatement
import Definitions.hex_6c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceUniformiserIdeleStatement
import Definitions.hex_6a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharUnramifiedInverseSplitPairStatement
import Definitions.hex_64.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConductorTimesSplitPrimesExponentsStatement
import Definitions.hex_95.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumIntegralIdelesEulerProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal Filter Topology
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.Euler
variable {E : Type} [Field E] [NumberField E]
variable {c : Ideal (OF E)} {χ : HChar E} {S : ℂ} (hω : ∀ u ∈ hatOUnits c, omega χ S u = 1)
  (hB : Summable (cs (hatOUnits c) (omega χ S) intI)) (hu : IsUnitary χ) (hS : 0 < S.re)
  {m : HeightOneSpectrum (OF E) → ℕ} (hm : ∀ v, m v ≤ expIn c v) [IsCMField E]
include hω hB hu hS hm
open Classical

theorem GlobalTheory.CMVal.Euler.FS_unr (hF : TrivOnF χ) (T : Finset (HeightOneSpectrum (𝓞 E))) {v : HeightOneSpectrum (OF E)} (hv : Splits v)
    (hk : m v = 1) (hT : ∀ w ∈ T, ¬ Over w v) {P : HeightOneSpectrum (𝓞 E)} (hP : Over P v) (h : UnrAt χ P)
    (hl : ∀ w, Over w v → LevelLe χ w 1) :
    FS c χ S m T = eFactor χ S v P * (∏ w ∈ fib v, eulerFactor χ S w) * FS c χ S m (fib v ∪ T) := by sorry
