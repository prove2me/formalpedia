-- Prove2me | Theorems.hex_47.hex_72.Thm_GlobalTheory_T_prime_pow_smul_phi_mem_lattice_of_mem_filtration
-- name    : GlobalTheory.T.prime_pow_smul_phi_mem_lattice_of_mem_filtration
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:34:43.917486+00:00
-- url     : https://prove2.me/theorems/477262b8-f504-5223-9bde-bc8fb7965227
-- title:
--   T: prime pow smul phi mem lattice of mem filtration
-- statement:
--   The T construction uses the prime pow smul phi mem lattice of mem filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulPhiMemLatticeOfMemFiltrationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulPhiMemLatticeOfMemFiltrationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_3a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulPhiMemLatticeOfMemFiltration
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_44.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulPhiMemLatticeOfMemFiltrationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prime_pow_smul_phi_mem_lattice_of_mem_filtration : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H) (j : ℕ), j < l → ∀ v ∈ D.FilMM j, ∃ v' ∈ D.MM, (l : K) ^ η • D.phi v = (l : K) ^ j • v' := by sorry
