-- Prove2me | Theorems.hex_1a.hex_a3.Thm_GlobalTheory_KumVal_cong_on_adjoin
-- name    : GlobalTheory.KumVal.cong_on_adjoin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:21:15.742868+00:00
-- url     : https://prove2.me/theorems/1aa3aa96-ca7e-56ad-a531-6333b00a55a8
-- title:
--   Kum Val: cong on adjoin
-- statement:
--   The Kum Val construction uses the cong on adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitMulPowOfKummerVanishesOnInertiaCurve.lean#L27-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitMulPowOfKummerVanishesOnInertiaCurve.lean#L27-L148

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_46.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertFixesRootOfUnitRatio
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertiaElementRestrictingToFiniteGalois
import Definitions.hex_4f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitMulPowOfKummerVanishesOnInertiaCurve
import Theorems.hex_77.hex_bb.Thm_GlobalTheory_InertiaMovesRoot_cong_on_adjoin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory GlobalTheory.KumVal

theorem GlobalTheory.KumVal.cong_on_adjoin : ∀ (W K : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field K] [Algebra W K]
    [IsFractionRing W K] (F : Type) [Field F]
    [Algebra K F] [Algebra W F] [IsScalarTower W K F]
    (O : ValuationSubring F),
    (∀ w : W, algebraMap W F w ∈ O) → (∀ w ∈ IsLocalRing.maximalIdeal W, algebraMap W F w ∈ O.nonunits) →
    ∀ (ϖ : W), Irreducible ϖ → ∀ (l : ℕ), l ≠ 0 → ∀ (x : F), x ^ l = algebraMap W F ϖ →
    ∀ (g : F ≃ₐ[K] F) (b : F), b ∈ IntermediateField.adjoin K {x} →
    O.valuation b ≤ 1 → O.valuation (g b - b) < 1 := by sorry
