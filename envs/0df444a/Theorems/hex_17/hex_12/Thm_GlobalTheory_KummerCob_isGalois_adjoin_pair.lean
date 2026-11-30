-- Prove2me | Theorems.hex_17.hex_12.Thm_GlobalTheory_KummerCob_isGalois_adjoin_pair
-- name    : GlobalTheory.KummerCob.isGalois_adjoin_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:02:45.699603+00:00
-- url     : https://prove2.me/theorems/171265b9-39b8-53c1-93ae-363387d9688e
-- title:
--   Kummer Cob: is Galois adjoin pair
-- statement:
--   The Kummer Cob construction uses the is Galois adjoin pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerDivisorDescendsFunctionField.lean#L42-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerDivisorDescendsFunctionField.lean#L42-L82

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_e5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZetaMemRange
import Definitions.hex_3d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExtensionPrimeNotMapComapLeSqStatement
import Definitions.hex_a8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivisorDescentModUnramifiedGaloisSubmoduleStatement
import Definitions.hex_e1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationEqOneOfPowEqSpanStatement
import Definitions.hex_8f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassGroupAffineCurveDivisibleCharZeroStatement
import Definitions.hex_77.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerDivisorDescendsFunctionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory GlobalTheory.KummerCob

theorem GlobalTheory.KummerCob.isGalois_adjoin_pair (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (N : ℕ) (ζ : Ω) (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) (hζK : ζ ∈ Set.range (algebraMap K Ω))
    (a b : K) (α β : Ω) (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ^ N = algebraMap K Ω a) (hβ : β ^ N = algebraMap K Ω b) :
    IsGalois K (IntermediateField.adjoin K {α, β}) := by sorry
