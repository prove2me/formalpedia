-- Prove2me | Theorems.hex_0a.hex_b2.Thm_GlobalTheory_BK_C_mem_S
-- name    : GlobalTheory.BK.C_mem_S
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:20:48.013184+00:00
-- url     : https://prove2.me/theorems/0ab2cc0e-fa21-532f-a469-9442e7b1c0ed
-- title:
--   BK: C mem S
-- statement:
--   The BK construction uses the C mem S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulPhiMemLatticeOfMemFiltration.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulPhiMemLatticeOfMemFiltration.lean#L53-L55

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_3a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulPhiMemLatticeOfMemFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]

theorem GlobalTheory.BK.C_mem_S {e : ℕ} {c : K} (hc : ‖c‖ ≤ 1) : C c ∈ S O K e := by sorry
