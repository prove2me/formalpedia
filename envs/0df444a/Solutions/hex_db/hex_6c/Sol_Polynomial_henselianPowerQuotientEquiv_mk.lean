-- Prove2me | solution 1 for Polynomial.henselianPowerQuotientEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:12:16.198161+00:00
-- url     : https://prove2.me/submissions/566ae020-6e51-4425-80be-30bc5a6b4fcf

import Mathlib
import Definitions.hex_11.hex_1f.Def_Polynomial_HenselianPowerQuotientEquivHeavy
import Theorems.hex_7e.hex_d9.Thm_Polynomial_henselianTruncationEquiv_mk
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_ArtinApprox_maximalIdeal_pairHenselization
import Theorems.hex_1c.hex_cf.Thm_WeilConjectures_ArtinApprox_pairHenselization_algHom_ext

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.henselianPowerQuotientEquiv_mk`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section
universe u
namespace Polynomial

/-- `henselianPowerQuotientEquiv` on polynomials -/
theorem _root_.solution
    (R : Type u) [CommRing R] [HenselianLocalRing R] (n : ℕ) (p : R[X]) :
    henselianPowerQuotientEquiv R n
      (Ideal.Quotient.mk (henselianPowerIdeal R n)
        (algebraMap R[X] (henselianOrigin R) p)) =
      Ideal.Quotient.mk (polynomialPowerIdeal R n) p := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n => exact henselianTruncationEquiv_mk R n p

end Polynomial
end

end
