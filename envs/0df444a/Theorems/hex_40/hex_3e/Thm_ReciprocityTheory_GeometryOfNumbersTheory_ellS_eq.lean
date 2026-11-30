-- Prove2me | Theorems.hex_40.hex_3e.Thm_ReciprocityTheory_GeometryOfNumbersTheory_ellS_eq
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.ellS_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:17:23.731408+00:00
-- url     : https://prove2.me/theorems/403ec851-8955-5175-92f9-7bb339eafa80
-- title:
--   Geometry Of Numbers Theory: ell S eq
-- statement:
--   The Geometry Of Numbers Theory construction uses the ell S eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L176-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L176-L181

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

theorem ReciprocityTheory.GeometryOfNumbersTheory.ellS_eq (h : HermFam K V) {r : ℕ} (v : Fin r → V) (R : ℝ) :
    ellS h v R = psi K r ⁻¹' ((Set.pi univ fun w => {u | qR (gramR h v w) u ≤ R ^ 2}) ×ˢ
      (Set.pi univ fun w : {w : InfinitePlace K // w.IsComplex} =>
        {u | qC (h.gram w.1.embedding v) u ≤ R ^ 2})) := by sorry
