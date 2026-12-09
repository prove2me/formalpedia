-- Prove2me | Theorems.hex_0c.hex_8b.Thm_GlobalTheory_ConjDeriv_hasFDerivAt_conj_conj
-- name    : GlobalTheory.ConjDeriv.hasFDerivAt_conj_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:33:43.764089+00:00
-- url     : https://prove2.me/theorems/0c8b3619-4a12-5f51-8e52-7bc49b548bf2
-- title:
--   Conj Deriv: has FDeriv At conj conj
-- statement:
--   The Conj Deriv construction uses the has FDeriv At conj conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateChartDerivative.lean#L31-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateChartDerivative.lean#L31-L61

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateChartDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.ConjDeriv
open GlobalTheory.ConjChart

theorem GlobalTheory.ConjDeriv.hasFDerivAt_conj_conj {n m : ℕ} {G : V n → V m} {v : V n}
    (hG : DifferentiableAt ℂ G (conjCoord n v)) :
    ∃ L' : V n →L[ℂ] V m, HasFDerivAt (fun w => conjCoord m (G (conjCoord n w))) L' v ∧
      ∀ ξ, L' ξ = conjCoord m (fderiv ℂ G (conjCoord n v) (conjCoord n ξ)) := by sorry
