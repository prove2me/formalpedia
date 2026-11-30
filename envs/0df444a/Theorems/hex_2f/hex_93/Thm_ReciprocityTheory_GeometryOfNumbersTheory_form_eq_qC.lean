-- Prove2me | Theorems.hex_2f.hex_93.Thm_ReciprocityTheory_GeometryOfNumbersTheory_form_eq_qC
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.form_eq_qC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:17:32.067899+00:00
-- url     : https://prove2.me/theorems/2f934e25-4407-56ab-ab81-4d6939b6d398
-- title:
--   Geometry Of Numbers Theory: form eq q C
-- statement:
--   The Geometry Of Numbers Theory construction uses the form eq q C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L94-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L94-L105

import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]

theorem ReciprocityTheory.GeometryOfNumbersTheory.form_eq_qC (h : HermFam K V) (σ : K →+* ℂ) {r : ℕ} {v : Fin r → V}
    (hli : LinearIndependent K v) {x : V} (hx : x ∈ Submodule.span K (Set.range v)) :
    (h.form σ x x).re = qC (h.gram σ v) (fun i => σ (crd hli x i)) := by sorry
