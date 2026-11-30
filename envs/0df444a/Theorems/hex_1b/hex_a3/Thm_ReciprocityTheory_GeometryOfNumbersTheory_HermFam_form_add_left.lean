-- Prove2me | Theorems.hex_1b.hex_a3.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_form_add_left
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.HermFam.form_add_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:08:32.357749+00:00
-- url     : https://prove2.me/theorems/1ba38217-e56e-5f50-9cbd-746c736bff09
-- title:
--   Herm Fam: form add left
-- statement:
--   The Herm Fam construction uses the form add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStA.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStA.lean#L59-L61

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_5b.hex_12.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_EllipsoidSt
import Definitions.hex_40.hex_d5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MeasurePreservingSwapPi
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module
open scoped ComplexOrder
open Matrix
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem ReciprocityTheory.GeometryOfNumbersTheory.HermFam.form_add_left (h : HermFam K V) (σ : K →+* ℂ) (x x' y : V) :
    h.form σ (x + x') y = h.form σ x y + h.form σ x' y := by sorry
