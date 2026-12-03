-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.isPrimOne_sub_of_prefix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:45:41.634179+00:00
-- url     : https://prove2.me/submissions/b97edaa8-e042-401f-857d-65219a5aa4a0

import Mathlib
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
import Theorems.hex_d1.hex_6d.Thm_GroundTheory_PAdicHodge_TeichLift_coeffHolderExp_pos_le_one
import Theorems.hex_40.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_mem_int_iff
import Theorems.hex_ae.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeff_add_sub_le
import Theorems.hex_84.hex_bd.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_neg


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
open Laurent Filter Topology UniformSpace Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ξ : T.int} (hξ : T.IsPrimOne ξ) {Y : T.int} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < T.ptRad ξ) (hY : T.PrefixLe (Y : Γ) 1 δ) :
    T.IsPrimOne (ξ - Y) ∧ T.ptRad (ξ - Y) = T.ptRad ξ := by
  have hr1 := T.ptRad_lt_one' hξ
  have hδ1 : δ < 1 := hδ.trans hr1
  have hrad : T.ptRad (ξ - Y) = T.ptRad ξ := by
    show ‖T.coeff ((ξ - Y : T.int) : Γ) 0‖ = ‖T.coeff (ξ : Γ) 0‖
    rw [show ((ξ - Y : T.int) : Γ) = (ξ : Γ) - Y from rfl, coeff_zero, coeff_zero, map_sub]
    refine ultra_norm_sub_eq_left ?_
    rw [← coeff_zero]
    exact (hY 0 (Nat.zero_le _)).trans_lt hδ
  refine ⟨⟨?_, ?_, ?_⟩, hrad⟩
  · intro h0
    have := hrad
    rw [ptRad, h0, norm_zero] at this
    exact (T.ptRad_pos' hξ).ne this
  · have := hrad; rw [ptRad] at this; rw [this]; exact hr1
  · have hx : T.PrefixLe (ξ : Γ) 1 1 := fun m _ => T.mem_int_iff.1 ξ.2 m
    have hy : T.PrefixLe (-(Y : Γ)) 1 δ := T.prefixLe_neg hY
    have hh := T.norm_coeff_add_sub_le 1 hδ0 hδ1.le hx hy 1 le_rfl
    rw [Real.one_rpow, one_mul, ← sub_eq_add_neg] at hh
    obtain ⟨ht0, -⟩ := coeffHolderExp_pos_le_one (p := p) 1
    have hlt : δ ^ coeffHolderExp p 1 < 1 := Real.rpow_lt_one hδ0 hδ1 ht0
    have e1 : ‖T.coeff (ξ : Γ) 1‖ = 1 := hξ.norm_coeff_one
    rw [show ((ξ - Y : T.int) : Γ) = (ξ : Γ) - Y from rfl]
    have := ultra_norm_sub_eq_left (a := T.coeff (ξ : Γ) 1)
      (b := T.coeff (ξ : Γ) 1 - T.coeff ((ξ : Γ) - Y) 1) (by
        rw [norm_sub_rev, e1]; exact hh.trans_lt hlt)
    rw [sub_sub_cancel, e1] at this
    exact this
end GroundTheory.PAdicHodge.TeichLift
