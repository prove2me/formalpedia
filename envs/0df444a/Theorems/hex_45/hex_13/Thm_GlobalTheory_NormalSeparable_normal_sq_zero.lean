-- Prove2me | Theorems.hex_45.hex_13.Thm_GlobalTheory_NormalSeparable_normal_sq_zero
-- name    : GlobalTheory.NormalSeparable.normal_sq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:15:28.986124+00:00
-- url     : https://prove2.me/theorems/4513625d-2b11-4ce6-802e-eab48b97e8c0
-- title:
--   Normal Separable: normal sq zero
-- statement:
--   The Normal Separable construction uses the normal sq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MinpolySeparableOfComplexNormalReading.lean#L57-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MinpolySeparableOfComplexNormalReading.lean#L57-L68

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_cb.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MinpolySeparableOfComplexNormalReading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw
open scoped TensorProduct
open GlobalTheory GlobalTheory.NormalSeparable
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.NormalSeparable.normal_sq_zero (U : Submodule ℂ H) (A A' : Module.End ℂ H) (hA : ∀ u ∈ U, A u ∈ U)
    (hA' : ∀ u ∈ U, A' u ∈ U)
    (hadj : ∀ u ∈ U, ∀ v ∈ U, inner ℂ (A u) v = inner ℂ u (A' v))
    (hc : ∀ u ∈ U, A (A' u) = A' (A u)) (u : H) (hu : u ∈ U) (h : A (A u) = 0) : A u = 0 := by sorry
