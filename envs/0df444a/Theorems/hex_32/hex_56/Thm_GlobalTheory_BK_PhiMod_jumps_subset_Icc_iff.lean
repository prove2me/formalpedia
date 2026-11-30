-- Prove2me | Theorems.hex_32.hex_56.Thm_GlobalTheory_BK_PhiMod_jumps_subset_Icc_iff
-- name    : GlobalTheory.BK.PhiMod.jumps_subset_Icc_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:48:18.065521+00:00
-- url     : https://prove2.me/theorems/32568d41-04fc-559f-926e-27a4f5fee3ea
-- title:
--   Phi Mod: jumps subset Icc iff
-- statement:
--   The Phi Mod construction uses the jumps subset Icc iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemLOfEPowSmulMem.lean#L606-L679
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemLOfEPowSmulMem.lean#L606-L679

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.PhiMod
open PowerSeries

theorem GlobalTheory.BK.PhiMod.jumps_subset_Icc_iff : ∀ (O K : Type) [CommRing O] [NormedField K]
    [IsUltrametricDist K] [Algebra O K] [_root_.GlobalTheory.BK.IsUnitBall O K] (l e a : ℕ) (ι : Type)
    [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
    [CompleteSpace K] (P : _root_.GlobalTheory.BK.PhiMod O K l e a ι) (η H : ℕ),
    P.jumps ⊆ Set.Icc (-(η : ℤ)) H ↔
      (∀ m ∈ P.M,
        _root_.GlobalTheory.BK.E K l e ^ H • m ∈ P.L) ∧
      ∀ m ∈ P.L,
        _root_.GlobalTheory.BK.E K l e ^ η • m ∈ P.M := by sorry
