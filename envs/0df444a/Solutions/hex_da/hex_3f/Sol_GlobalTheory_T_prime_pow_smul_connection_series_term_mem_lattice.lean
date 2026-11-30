-- Prove2me | solution 1 for GlobalTheory.T.prime_pow_smul_connection_series_term_mem_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:09:53.972422+00:00
-- url     : https://prove2.me/submissions/5e8c846c-c2e2-4e85-b59b-0d5248ffc069

import Mathlib
import Definitions.hex_8f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulConnectionSeriesTermMemLattice
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_61.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulConnectionSeriesTermMemLatticeStatement
import Theorems.hex_68.hex_b3.Thm_GlobalTheory_BK_lphi_pow_conn_X_pow_smul_mem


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), ∀ (y₀ : Vec K a ι), 1 ≤ η → E K l e ^ η • y₀ ∈ D.M → ∀ n : ℕ, ∃ w ∈ D.MM, (l : K) ^ (H + 2 * η + n * (η - 1)) • (D.lphi ^ (n + 1)) (D.conn ((X : K⟦X⟧) ^ e • y₀)) = (X : K⟦X⟧) ^ (e * l ^ (n + 1)) • w := by
  first | exact @GlobalTheory.BK.lphi_pow_conn_X_pow_smul_mem | exact GlobalTheory.BK.lphi_pow_conn_X_pow_smul_mem | (intros; apply GlobalTheory.BK.lphi_pow_conn_X_pow_smul_mem <;> assumption)
end _root_.GlobalTheory.T
