-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Hk.Bern.rel_of_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:26:56.447521+00:00
-- url     : https://prove2.me/submissions/4e90eaf8-684b-4072-8ebc-5f29f36a868b

import Mathlib
import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Equiv
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.Hk
variable (R : Type) [CommRing R] (n : ℕ)
variable {R n}
open UpperTheory.V.AlgebraTools.Hk.Bern
variable {q : R} {H : Type} [Ring H] [Algebra R H] (b : Bern n q H)
namespace UpperTheory.V.AlgebraTools.Hk.Bern
theorem _root_.solution {H : Type} [Ring H] [Algebra R H] {q : R} (hq : IsUnit q) (T x y : H)
    (hT : T * T = (q - 1) • T + q • (1 : H)) (h : T * y * T = q • x) :
    T * x = y * T + (q - 1) • x ∧ T * y = x * T - (q - 1) • x := by
  have cancel : ∀ a c : H, q • a = q • c → a = c := by
    intro a c hac
    obtain ⟨u, rfl⟩ := hq
    have := congrArg (fun z => ((u⁻¹ : Rˣ) : R) • z) hac
    simpa [smul_smul] using this
  constructor
  · apply cancel
    rw [← mul_smul_comm, ← h, ← mul_assoc, ← mul_assoc, hT]
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, h]
    rw [smul_add, smul_comm q (q - 1) x]
    abel
  · apply cancel
    symm
    rw [smul_sub, ← smul_mul_assoc, ← h, mul_assoc (T * y), hT, mul_add, mul_smul_comm,
      mul_smul_comm, mul_one, h, smul_comm q (q - 1) x]
    abel
end UpperTheory.V.AlgebraTools.Hk.Bern
