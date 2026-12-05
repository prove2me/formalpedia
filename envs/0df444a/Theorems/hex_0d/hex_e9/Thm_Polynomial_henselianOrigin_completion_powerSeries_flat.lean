-- Prove2me | Theorems.hex_0d.hex_e9.Thm_Polynomial_henselianOrigin_completion_powerSeries_flat
-- name    : Polynomial.henselianOrigin_completion_powerSeries_flat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:19:54.704534+00:00
-- url     : https://prove2.me/theorems/0de93896-227e-5d6e-960e-2b9759b85883
-- title:
--   $R\langle t\rangle\to R[[t]]$ is flat
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$. $e$ is a ring isomorphism from the $t$-adic completion of $R\langle t\rangle$ to $R[[t]]$ compatible with truncations: for every $n$, the image of $z$ in $R\langle t\rangle/(t^n)\cong R[t]/(t^n)$ is the truncation of $e(z)$. For a noetherian henselian local ring $R$ there is such an $e$ for which $R\langle t\rangle\to R[[t]]$ is injective and flat.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 (reductions to $A$ normal; $A\{t\}\otimes_AA'=A'\{t\}$; the $t$-adic completion of $A'\{t\}$ is $A'[[t]]$), p. 77 (PDF p. 93). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 97.2 (tag 00MB), p. 227. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_11.hex_1f.Def_Polynomial_HenselianPowerQuotientEquivHeavy
import Mathlib
import Definitions.hex_65.hex_77.Def_Polynomial_HenselianPowerSeriesCompletion

open Polynomial
set_option autoImplicit false
universe u

theorem Polynomial.henselianOrigin_completion_powerSeries_flat
    (R : Type u) [hR : CommRing R] [hHensel : HenselianLocalRing R]
    [hNoeth : IsNoetherianRing R] :
    ∃ e : AdicCompletion (henselianVariableIdeal R) (henselianOrigin R) ≃+* PowerSeries R,
      (∀ (n : ℕ) (z : AdicCompletion (henselianVariableIdeal R) (henselianOrigin R)),
        henselianPowerQuotientEquiv R n (henselianCompletionEval R n z) =
          Ideal.Quotient.mk (polynomialPowerIdeal R n) (PowerSeries.trunc n (e z))) ∧
      Function.Injective
        (e.toRingHom.comp (algebraMap (henselianOrigin R)
          (AdicCompletion (henselianVariableIdeal R) (henselianOrigin R)))) ∧
      (e.toRingHom.comp (algebraMap (henselianOrigin R)
        (AdicCompletion (henselianVariableIdeal R) (henselianOrigin R)))).Flat := by sorry
