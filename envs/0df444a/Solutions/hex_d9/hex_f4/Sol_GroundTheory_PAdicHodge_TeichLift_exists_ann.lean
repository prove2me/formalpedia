-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:46:56.193572+00:00
-- url     : https://prove2.me/submissions/f88dfc3d-ee72-47b8-8ff6-434f6bade317

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {s : ℝ} (hs0 : 0 < s) (hs : s ≤ (ρ0 : ℝ) / 2) :
    ∃ k, annLo ρ0 k ≤ s ∧ s ≤ annHi ρ0 k := by
  have ht : 1 ≤ (ρ0 : ℝ) / 2 / s := by rw [le_div_iff₀ hs0, one_mul]; exact hs
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ht (show (1 : ℝ) < 2 by norm_num)
  refine ⟨n, ?_, ?_⟩
  · unfold annLo
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hs0] at hn2
    have e : s * 2 ^ (n + 2) = 2 * (2 ^ (n + 1) * s) := by ring
    rw [e]; linarith
  · unfold annHi
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hs0] at hn1
    have e : s * 2 ^ (n + 1) = 2 * (2 ^ n * s) := by ring
    rw [e]; linarith
end GroundTheory.PAdicHodge.TeichLift
