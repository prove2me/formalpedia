-- Prove2me | Theorems.hex_3d.hex_96.Thm_Polynomial_henselianOrigin_local_noetherian_variable
-- name    : Polynomial.henselianOrigin_local_noetherian_variable
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:13.356309+00:00
-- url     : https://prove2.me/theorems/3d969987-15fd-54e9-b11d-231a9ccca85b
-- title:
--   $R\langle t\rangle$ is local noetherian with $t$ in its maximal ideal
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$. If $R$ is noetherian local, then $R\langle t\rangle$ is local noetherian and $t$ lies in its maximal ideal.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 46.3 (tag 06LJ), p. 114. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 155.1 (tag 04GN), p. 420. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation

open Polynomial
set_option autoImplicit false
universe u
open IsLocalRing

theorem Polynomial.henselianOrigin_local_noetherian_variable
    (R : Type u) [hRing : CommRing R] [hLocal : IsLocalRing R]
    [hNoetherian : IsNoetherianRing R] :
    IsLocalRing (henselianOrigin R) ∧
    IsNoetherianRing (henselianOrigin R) ∧
    algebraMap R[X] (henselianOrigin R) (X : R[X]) ∈
      maximalIdeal (henselianOrigin R) := by sorry
