-- Prove2me | Theorems.hex_45.hex_3e.Thm_GlobalTheory_CycInertia_exists_aut_pow
-- name    : GlobalTheory.CycInertia.exists_aut_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:53:22.892801+00:00
-- url     : https://prove2.me/theorems/453e8941-38c8-4ac7-a9cd-84cbcb4fdc9a
-- title:
--   Cyc Inertia: exists aut pow
-- statement:
--   The Cyc Inertia construction uses the exists aut pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicCharInertiaSurjective.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicCharInertiaSurjective.lean#L10-L17

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_14.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrimeStatement
import Definitions.hex_57.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRatStatement
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField Polynomial
open GlobalTheory GlobalTheory.CycInertia

theorem GlobalTheory.CycInertia.exists_aut_pow {K L : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} K L] (hirr : Irreducible (cyclotomic n K))
    {a : ℕ} (ha : a.Coprime n) :
    ∃ (τ : L ≃ₐ[K] L) (z : L), IsPrimitiveRoot z n ∧ τ z = z ^ a := by sorry
