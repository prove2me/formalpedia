-- Prove2me | solution 1 for Formalism.CL.CSharpG.uu_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:52:52.389153+00:00
-- url     : https://prove2.me/submissions/8a03c926-d67a-4c97-bb32-e23fc7df73d3

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_64.hex_d8.Thm_Formalism_CL_CSharpG_phiIter_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution (g : ℕ) : uu p (g + 1) = 1 + hh p g := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set F : PowerSeries ℚ_[p] := ((phiIter p g : Polynomial ℚ_[p]) : PowerSeries ℚ_[p]) with hF
  have hu : uu p g = C ((p:ℚ_[p])⁻¹) * F := by simp [uu, F, PowerSeries.smul_eq_C_mul]
  have hu1 : uu p (g + 1) =
      C ((p:ℚ_[p])⁻¹) * (F ^ p - C (p:ℚ_[p]) * F ^ (p - 1) + C (p:ℚ_[p])) := by
    simp only [uu, phiIter_succ, phiPoly, PowerSeries.smul_eq_C_mul, Polynomial.add_comp,
      Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.C_comp, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, F]
  have hc : C ((p:ℚ_[p])⁻¹) * C (p:ℚ_[p]) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hp0, map_one]
  rw [hu1, hh, hu, map_pow]
  set a := C ((p:ℚ_[p])⁻¹)
  set c := C (p:ℚ_[p])
  have hk : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
  set k := p - 1
  have hck : (a * c) ^ k = 1 := by rw [hc, one_pow]
  have hpow : ∀ x : PowerSeries ℚ_[p], x ^ p = x ^ k * x := fun x => by
    rw [← pow_succ, ← hk]
  simp only [hpow]
  linear_combination (1 - F ^ k) * hc - (a * F ^ (k + 1) - F ^ k) * hck
end Formalism.CL.CSharpG
