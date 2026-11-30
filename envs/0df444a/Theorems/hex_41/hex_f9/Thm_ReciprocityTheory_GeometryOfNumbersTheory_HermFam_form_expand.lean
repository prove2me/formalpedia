-- Prove2me | Theorems.hex_41.hex_f9.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_form_expand
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.HermFam.form_expand
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:40:53.89654+00:00
-- url     : https://prove2.me/theorems/41f9f914-184b-5d1a-9af1-37f727958011
-- title:
--   Herm Fam: form expand
-- statement:
--   The Herm Fam construction uses the form expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStA.lean#L76-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStA.lean#L76-L85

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

theorem ReciprocityTheory.GeometryOfNumbersTheory.HermFam.form_expand (h : HermFam K V) (σ : K →+* ℂ) {n : ℕ} (c : Fin n → K)
    (v : Fin n → V) :
    h.form σ (∑ i, c i • v i) (∑ j, c j • v j) =
      ∑ i, ∑ j, starRingEnd ℂ (σ (c i)) * h.gram σ v i j * σ (c j) := by sorry
