-- Prove2me | solution 1 for Formalism.CL.CSOddG.U_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:02:37.865534+00:00
-- url     : https://prove2.me/submissions/fd6364b6-d755-4546-8994-d0694944c585

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Theorems.hex_67.hex_6d.Thm_Formalism_CL_CSOddG_pQ_ne
import Theorems.hex_0f.hex_65.Thm_P2M_Formalism_CL_CSOddG_phiIter_succ__186699c19445

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSOddG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSOddG
theorem _root_.solution (g : ℕ) : U p (g + 1) =
    Polynomial.C ((p : ℚ_[p]) ^ (p - 1)) * U p g ^ (p - 1) * (U p g - 1) + 1 := by
  have hab : Polynomial.C ((p : ℚ_[p])⁻¹) * Polynomial.C (p : ℚ_[p]) = 1 := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ pQ_ne, Polynomial.C_1]
  have hQ : phiIter p g = Polynomial.C (p : ℚ_[p]) * U p g := by
    rw [U, ← mul_assoc, mul_comm (Polynomial.C (p : ℚ_[p])), hab, one_mul]
  have hpow : ∀ x : Polynomial ℚ_[p], x ^ p = x ^ (p - 1) * x := fun x => by
    rw [← pow_succ, Nat.sub_add_cancel hp.1.one_le]
  rw [U, phiIter_succ', hQ]
  simp only [phiPoly, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_pow_comp]
  rw [hpow, mul_pow, Polynomial.C_pow]
  set a := Polynomial.C (p : ℚ_[p])
  set b := Polynomial.C ((p : ℚ_[p])⁻¹)
  set u := U p g
  linear_combination (a ^ (p - 1) * u ^ (p - 1) * u - a ^ (p - 1) * u ^ (p - 1) + 1) * hab
end Formalism.CL.CSOddG
