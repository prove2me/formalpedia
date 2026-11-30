-- Prove2me | Theorems.hex_09.hex_a8.Thm_GlobalTheory_NModHigh_smulTot_mem_MMHigh
-- name    : GlobalTheory.NModHigh.smulTot_mem_MMHigh
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:05:51.31486+00:00
-- url     : https://prove2.me/theorems/09a894b1-6a40-5656-bb02-860e6cb6fc3f
-- title:
--   NMod High: smul Tot mem MMHigh
-- statement:
--   The NMod High construction uses the smul Tot mem MMHigh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L406-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyReductionModuloHighDegree.lean#L406-L420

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
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
attribute [local instance] GlobalTheory.NModHigh._p2m_local_instance_17695aa011_404

theorem GlobalTheory.NModHigh.smulTot_mem_MMHigh (P : PhiMod O K l e a ι) {f : ZMod a → K⟦X⟧} (hf : ∀ τ, f τ ∈ A O K)
    {v : Vec K a ι} (hv : v ∈ MMHigh P) : f • v ∈ MMHigh P := by sorry
