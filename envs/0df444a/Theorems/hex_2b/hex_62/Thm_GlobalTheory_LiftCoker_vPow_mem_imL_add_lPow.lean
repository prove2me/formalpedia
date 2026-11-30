-- Prove2me | Theorems.hex_2b.hex_62.Thm_GlobalTheory_LiftCoker_vPow_mem_imL_add_lPow
-- name    : GlobalTheory.LiftCoker.vPow_mem_imL_add_lPow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:31:56.0243+00:00
-- url     : https://prove2.me/theorems/2b6255f0-a083-5623-92ac-7c7b53a63c49
-- title:
--   Lift Coker: v Pow mem im L add l Pow
-- statement:
--   The Lift Coker construction uses the v Pow mem im L add l Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VPowLatticeLeImageAddLPowOfFiniteCokernel.lean#L14-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VPowLatticeLeImageAddLPowOfFiniteCokernel.lean#L14-L58

import Mathlib
import Definitions.hex_06.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMemA
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_3b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIdealDegreeBoundStatement
import Definitions.hex_1c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsVariablePowSmulEqZeroOfFiniteLengthStatement
import Definitions.hex_05.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColonIdealMapExpandLeFrobeniusStatement
import Definitions.hex_82.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColonIdealFrobeniusLeMapExpandStatement
import Definitions.hex_f3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinPowMulMemColonIdealFrobeniusStatement
import Definitions.hex_3c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VPowLatticeLeImageAddLPowOfFiniteCokernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK Matrix GlobalTheory.LiftCoker

theorem GlobalTheory.LiftCoker.vPow_mem_imL_add_lPow : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (κ : Type) [Fintype κ] [DecidableEq κ] (η H : ℕ) (D₁ : BKDat O K l e a ι η H) (D₂ : BKDat O K l e a κ η H) (F : BKHom D₁ D₂), IsFiniteLength (A O K) F.coker → ∀ b : ℕ, 1 ≤ b → H + η + b ≤ l → ∀ x ∈ D₂.L, ∃ y ∈ D₁.L, ∃ z ∈ D₂.L, ((X : K⟦X⟧) ^ e) ^ (H + η + b) • x = F.app y + (l : K) ^ b • z := by sorry
