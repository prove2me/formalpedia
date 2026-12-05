-- Prove2me | Theorems.hex_20.hex_07.Thm_WeilConjectures_Etale_exists_tHens_eval
-- name    : WeilConjectures.Etale.exists_tHens_eval
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:32.58937+00:00
-- url     : https://prove2.me/theorems/2007c65d-4408-5cc5-9b82-636111520da3
-- title:
--   Evaluation at $t=0$ extends to $A\{t\}$
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. For a henselian local ring $A$ there is a ring map $A\{t\}\to A$ extending $p\mapsto p(0)$ on $A[t]$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors
open WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.Etale.Henselization

theorem WeilConjectures.Etale.exists_tHens_eval (A : Type) [CommRing A] [HenselianLocalRing A] :
    ∃ ev : THens A (maximalIdeal A) →+* A,
      ∀ p : A[X], ev (algebraMap A[X] (THens A (maximalIdeal A)) p) = p.eval 0 := by sorry
