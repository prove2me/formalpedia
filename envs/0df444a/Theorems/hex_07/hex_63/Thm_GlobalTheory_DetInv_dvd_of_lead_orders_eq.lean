-- Prove2me | Theorems.hex_07.hex_63.Thm_GlobalTheory_DetInv_dvd_of_lead_orders_eq
-- name    : GlobalTheory.DetInv.dvd_of_lead_orders_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:36:28.656848+00:00
-- url     : https://prove2.me/theorems/07637731-ca03-5eb6-a0b3-1ff637482f4c
-- title:
--   Det Inv: dvd of lead orders eq
-- statement:
--   The Det Inv construction uses the dvd of lead orders eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfLeadOrdersEq.lean#L8-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfLeadOrdersEq.lean#L8-L48

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_12.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityOfVanishingPowersStatement
import Definitions.hex_ef.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfLeadOrdersEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.dvd_of_lead_orders_eq : ∀ (R C ι : Type) [CommRing R] [Field C] (f : ι → (R →+* C))
    (ξ : R) (N : ℕ) (a : ι → ℕ) (c c' : ι → C) (Δ Δ' u u' g g' g₁ : R),
    ξ ∈ nonZeroDivisors R → (∀ i, f i ξ = 0) → (∀ r : R, (∀ i, f i r = 0) → ξ ∣ r) →
    (∀ i, a i ≤ N) → (∀ i, c i ≠ 0) → (∀ i, Lead (f i) ξ Δ (a i) (c i)) →
    (∀ i, Lead (f i) ξ Δ' (a i) (c' i)) → Δ = g * u → Δ' = g' * u' → (∀ i, f i u' ≠ 0) →
    g * g₁ = ξ ^ N → g ∣ g' := by sorry
