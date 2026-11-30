-- Prove2me | Theorems.hex_3a.hex_7e.Thm_GlobalTheory_AnalyticDense_orbit_mem_closure
-- name    : GlobalTheory.AnalyticDense.orbit_mem_closure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:23:11.507233+00:00
-- url     : https://prove2.me/theorems/3a7e9dff-446b-5a63-b50c-a97982a8d41b
-- title:
--   Analytic Dense: orbit mem closure
-- statement:
--   The Analytic Dense construction uses the orbit mem closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DenseRangeFiniteVectorsDiscreteSeries.lean#L51-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DenseRangeFiniteVectorsDiscreteSeries.lean#L51-L73

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_ad.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFactorialBound
import Definitions.hex_64.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartanStatement
import Definitions.hex_c0.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DenseRangeFiniteVectorsDiscreteSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
noncomputable section
open GlobalTheory GlobalTheory.AnalyticDense
open GlobalTheory.FockTensor

theorem GlobalTheory.AnalyticDense.orbit_mem_closure {p q : ℕ} {T : GrpData p q} (D : DSRep T) {Y : Mat p q}
    (hY : Y ∈ upq p q)
    (hb : ∀ y, ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧
      ∀ k : ℕ, ‖D.ι ((D.HK.act Y ^ k) y)‖ ≤ C * ρ ^ k * (k.factorial : ℝ))
    (t : ℝ) (x : D.U.H) (hx : x ∈ (LinearMap.range D.ι).topologicalClosure) :
    D.U.π (T.expt (t • Y)) x ∈ (LinearMap.range D.ι).topologicalClosure := by sorry
