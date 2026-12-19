-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.norm_ptEvalB_of_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:18:40.766739+00:00
-- url     : https://prove2.me/submissions/879fe4bd-5c40-4b1b-a5e1-529264075b66

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Theorems.hex_a1.hex_49.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_monoB
import Theorems.hex_57.hex_bd.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_sub_monoB_lt
import Theorems.hex_c3.hex_9b.Thm_GroundTheory_PAdicHodge_TeichLift_ptEvalB_monoB
import Theorems.hex_a9.hex_3a.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_mem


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
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ξ : T.int} (hξ : T.IsPrimOne ξ) {b : T.B}
    (hb : ConvergesAt (T.coeffB b) (T.ptRad ξ)) (hb0 : T.coeffB b ≠ 0)
    (hli : lowIndex (T.coeffB b) (T.ptRad ξ) = highIndex (T.coeffB b) (T.ptRad ξ)) :
    ‖T.ptEvalB hξ b‖ = gaussNorm (T.coeffB b) (T.ptRad ξ) := by
  have hr0 := T.ptRad_pos' hξ
  have hr1 := T.ptRad_lt_one' hξ
  set i := lowIndex (T.coeffB b) (T.ptRad ξ)
  set m := T.monoB i (T.coeffB b i)
  have hmc : ConvergesAt (T.coeffB m) (T.ptRad ξ) := by
    rw [coeffB_monoB]; exact convergesAt_pi_single _ _ _
  have hdc : ConvergesAt (T.coeffB (b - m)) (T.ptRad ξ) := by
    rw [sub_eq_add_neg]
    exact (T.convergesAt_coeffB_add hr0 hr1 hb (T.convergesAt_coeffB_neg hr0 hr1 hmc).1).1
  have hlt := T.gaussNorm_sub_monoB_lt hr0 hb hb0 hli
  have hdom : gaussNorm (T.coeffB b) (T.ptRad ξ) = ‖T.coeffB b i‖ * T.ptRad ξ ^ i :=
    (lowIndex_mem hr0 hb hb0).symm
  have h1 : ‖T.ptEvalB hξ m‖ = gaussNorm (T.coeffB b) (T.ptRad ξ) := by
    rw [T.ptEvalB_monoB hξ, hdom]
  have h2 : ‖T.ptEvalB hξ (b - m)‖ < gaussNorm (T.coeffB b) (T.ptRad ξ) :=
    (T.norm_ptEvalB_le hξ hdc).trans_lt hlt
  have e : b = m + (b - m) := by ring
  rw [e, T.ptEvalB_add hξ hmc hdc, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (by rw [h1]; exact h2.ne'), h1, max_eq_left h2.le]
  rw [← e]
end GroundTheory.PAdicHodge.TeichLift
