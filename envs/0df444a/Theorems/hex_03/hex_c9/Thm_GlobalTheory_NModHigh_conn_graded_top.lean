-- Prove2me | Theorems.hex_03.hex_c9.Thm_GlobalTheory_NModHigh_conn_graded_top
-- name    : GlobalTheory.NModHigh.conn_graded_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:35:12.147811+00:00
-- url     : https://prove2.me/theorems/03c95a48-cb28-4ed4-90b5-f2a8b8330019
-- title:
--   NMod High: conn graded top
-- statement:
--   The NMod High construction uses the conn graded top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L172-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L172-L183

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a] [NeZero e]

theorem GlobalTheory.NModHigh.conn_graded_top (hR : RingModHigh O K l e) (P : PhiMod O K l e a ι)
    (hX : ∀ m ∈ P.MM, ∃ w ∈ P.MM, P.conn m = (X : K⟦X⟧) • w) (i : ℕ) {x : Vec K a ι}
    (hx : x ∈ uL P i) : P.conn x - i • x ∈ uL P (i + 1) ⊔ MMHigh P := by sorry
