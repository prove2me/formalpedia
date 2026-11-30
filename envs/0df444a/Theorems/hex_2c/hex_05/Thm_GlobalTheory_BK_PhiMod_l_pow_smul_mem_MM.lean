-- Prove2me | Theorems.hex_2c.hex_05.Thm_GlobalTheory_BK_PhiMod_l_pow_smul_mem_MM
-- name    : GlobalTheory.BK.PhiMod.l_pow_smul_mem_MM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:02:14.772884+00:00
-- url     : https://prove2.me/theorems/2c05f7ee-d702-44dd-ba74-3209ba7f8e3a
-- title:
--   Phi Mod: l pow smul mem MM
-- statement:
--   The Phi Mod construction uses the l pow smul mem MM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSmulMemMMOfEqLphiUAdd.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSmulMemMMOfEqLphiUAdd.lean#L92-L95

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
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
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
open GlobalTheory.BK.PhiMod
variable (P : PhiMod O K l e a ι)
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [_root_.GlobalTheory.BK.IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
variable (P : _root_.GlobalTheory.BK.PhiMod O K l e a ι)
omit [Fact l.Prime] [NormedAlgebra ℚ_[l] K]

theorem GlobalTheory.BK.PhiMod.l_pow_smul_mem_MM (n : ℕ) {v : _root_.GlobalTheory.BK.Vec K a ι} (hv : v ∈ P.MM) :
    (l : K) ^ n • v ∈ P.MM := by sorry
