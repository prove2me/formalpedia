-- Prove2me | Theorems.hex_2c.hex_88.Thm_GlobalTheory_IntegralityComp_Ezpow_smul_FilMM_mem
-- name    : GlobalTheory.IntegralityComp.Ezpow_smul_FilMM_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:22:12.766121+00:00
-- url     : https://prove2.me/theorems/2c884c9a-7874-5962-9f91-ea365882527d
-- title:
--   Integrality Comp: Ezpow smul Fil MM mem
-- statement:
--   The Integrality Comp construction uses the Ezpow smul Fil MM mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinIntegralityComputation.lean#L66-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinIntegralityComputation.lean#L66-L86

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingEqIntegralAddEisensteinFiltrationStatement
import Definitions.hex_6c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemEisensteinFiltrationEqEisensteinPowMulDiscStatement
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinIntegralityComputation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix
noncomputable section
open GlobalTheory GlobalTheory.IntegralityComp
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [TameDescentExponentData K l e a] {η H : ℕ} (D : BKDat O K l e a ι η H)

theorem GlobalTheory.IntegralityComp.Ezpow_smul_FilMM_mem (hηH : η < H) {f : Vec K a ι} (hf : f ∈ D.FilMM (10 * H)) :
    Ezpow K l e (-(2 * H : ℤ)) • f ∈ D.Man := by sorry
