-- Prove2me | Theorems.hex_3a.hex_8c.Thm_GlobalTheory_CycInertial_core
-- name    : GlobalTheory.CycInertial.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:57:52.905796+00:00
-- url     : https://prove2.me/theorems/3a8c8acf-f252-4102-8284-61a8519baa6f
-- title:
--   Cyc Inertial: core
-- statement:
--   The Cyc Inertial construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicPrimePowAutomorphismInertialAtPrime.lean#L247-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicPrimePowAutomorphismInertialAtPrime.lean#L247-L301

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField
open GlobalTheory GlobalTheory.CycInertial
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem GlobalTheory.CycInertial.core [CharZero K] (w : Valuation K Γ) {l k : ℕ} [Fact l.Prime] (hw : w (l : K) < 1)
    {z : K} (hz : IsPrimitiveRoot z (l ^ (k + 1)))
    (hfrac : ∀ x : K, ∃ r s : Algebra.adjoin ℤ ({z} : Set K), s ≠ 0 ∧ x = r / s) (τ : K →+* K) :
    (∀ x, w x ≤ 1 → w (τ x - x) < 1) ∧ (∀ x, w (τ x) ≤ 1 ↔ w x ≤ 1) := by sorry
