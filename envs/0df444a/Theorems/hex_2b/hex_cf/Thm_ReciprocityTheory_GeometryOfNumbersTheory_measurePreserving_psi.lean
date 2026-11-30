-- Prove2me | Theorems.hex_2b.hex_cf.Thm_ReciprocityTheory_GeometryOfNumbersTheory_measurePreserving_psi
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.measurePreserving_psi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:17:37.080497+00:00
-- url     : https://prove2.me/theorems/2bcf0d4c-b560-5bb6-ba1e-61b13589fff5
-- title:
--   Geometry Of Numbers Theory: measure Preserving psi
-- statement:
--   The Geometry Of Numbers Theory construction uses the measure Preserving psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L166-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L166-L174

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

theorem ReciprocityTheory.GeometryOfNumbersTheory.measurePreserving_psi (r : ℕ) :
    MeasurePreserving (psi K r) volume
      ((Measure.pi fun _ => Measure.pi fun _ => volume).prod
        (Measure.pi fun _ => Measure.pi fun _ => volume)) := by sorry
