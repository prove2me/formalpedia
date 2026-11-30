-- Prove2me | Theorems.hex_1d.hex_8a.Thm_GlobalTheory_CycInertial_val_le_one
-- name    : GlobalTheory.CycInertial.val_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:57:10.244064+00:00
-- url     : https://prove2.me/theorems/1d8a76f1-e26b-480f-99b5-e274136dcf71
-- title:
--   Cyc Inertial: val le one
-- statement:
--   The Cyc Inertial construction uses the val le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicPrimePowAutomorphismInertialAtPrime.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicPrimePowAutomorphismInertialAtPrime.lean#L10-L29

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

theorem GlobalTheory.CycInertial.val_le_one (w : Valuation K Γ) {z : K} {n : ℕ} (hn : n ≠ 0) (hz : z ^ n = 1)
    (r : Algebra.adjoin ℤ ({z} : Set K)) : w (r : K) ≤ 1 := by sorry
