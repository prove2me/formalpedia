-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_prefixLe___pow_mul_11716f2d9d83
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:59:56.13771+00:00
-- url     : https://prove2.me/submissions/5683a44e-69c2-4044-8a73-c0a8d5aaa3d8

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_51.hex_3a.Thm_GroundTheory_PAdicHodge_TeichLift_PrefixLe_nonneg
import Theorems.hex_e7.hex_36.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___pow_mul_add_de69595147c6
import Theorems.hex_a9.hex_ba.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___pow_mul_of_lt_398143255abf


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
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {D : Γ} {n : ℕ} {b : ℝ} (hD : T.PrefixLe D n b) (i : ℕ) :
    T.PrefixLe (T.π ^ i * D) n b := by
  intro m hm
  rcases lt_or_ge m i with h | h
  · rw [T.coeff_π_pow_mul_of_lt _ h, norm_zero]; exact hD.nonneg
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [coeff_π_pow_mul_add]
    exact hD m' (by omega)
end GroundTheory.PAdicHodge.TeichLift
