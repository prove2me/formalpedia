-- Prove2me | Theorems.hex_12.hex_07.Thm_WeilConjectures_Etale_tHensLocalization_ne_zero
-- name    : WeilConjectures.Etale.tHensLocalization_ne_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:32.915101+00:00
-- url     : https://prove2.me/theorems/12074489-161c-55d2-a8f7-416801270c12
-- title:
--   A nonzero element of $A$ stays nonzero in $A\{t\}$ localized
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. Let $A$ be a noetherian henselian local domain, $\mathfrak p$ a prime, $\pi\neq0$ and $R$ the localization of $A\{t\}$ at the image of $A\setminus\mathfrak p$, assumed to be a domain. Then the image of $\pi$ in $R$ is nonzero.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.tHensLocalization_ne_zero (A : Type) [CommRing A] [IsDomain A] [HenselianLocalRing A]
    [IsNoetherianRing A]
    (p : Ideal A) [p.IsPrime] (π : A) (hπ0 : π ≠ 0)
    (R : Type) [CommRing R] [Algebra (THens A (maximalIdeal A)) R]
    [IsLocalization (p.primeCompl.map (tBase A (maximalIdeal A))) R] [IsDomain R] :
    algebraMap (THens A (maximalIdeal A)) R (tBase A (maximalIdeal A) π) ≠ 0 := by sorry
