-- Prove2me | Theorems.hex_48.hex_c0.Thm_GlobalTheory_BK_SubJumps_shiftE_zero
-- name    : GlobalTheory.BK.SubJumps.shiftE_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:43:37.239723+00:00
-- url     : https://prove2.me/theorems/48c091b3-a598-5b90-8c97-cffe5baac8ef
-- title:
--   Sub Jumps: shift E zero
-- statement:
--   The Sub Jumps construction uses the shift E zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinJumpsSubsetOfSplitMono.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinJumpsSubsetOfSplitMono.lean#L48-L50

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.SubJumps
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {η H : ℕ}
omit [CompleteSpace K] [NeZero a] [TameDescentExponentData K l e a] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.BK.SubJumps.shiftE_zero {B : Subalgebra O K⟦X⟧} (W : Submodule B (Vec K a ι)) {v : Vec K a ι} :
    v ∈ shiftE l e 0 W ↔ v ∈ W := by sorry
