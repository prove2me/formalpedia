-- Prove2me | Theorems.hex_2d.hex_10.Thm_GlobalTheory_NModHigh_conn_mem_MMHigh
-- name    : GlobalTheory.NModHigh.conn_mem_MMHigh
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:16:59.746805+00:00
-- url     : https://prove2.me/theorems/2d10ee6f-9d04-45ab-a8cd-6d6cc240ee49
-- title:
--   NMod High: conn mem MMHigh
-- statement:
--   The NMod High construction uses the conn mem MMHigh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L141-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L141-L155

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

theorem GlobalTheory.NModHigh.conn_mem_MMHigh (hR : RingModHigh O K l e) (P : PhiMod O K l e a ι)
    (hMM : ∀ m ∈ P.MM, P.conn m ∈ P.MM) {v : Vec K a ι} (hv : v ∈ MMHigh P) :
    P.conn v ∈ MMHigh P := by sorry
