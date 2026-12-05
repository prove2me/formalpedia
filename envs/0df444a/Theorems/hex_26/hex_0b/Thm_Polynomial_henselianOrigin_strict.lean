-- Prove2me | Theorems.hex_26.hex_0b.Thm_Polynomial_henselianOrigin_strict
-- name    : Polynomial.henselianOrigin_strict
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:19.105834+00:00
-- url     : https://prove2.me/theorems/260b603f-1a17-5165-af4b-433a86d280e4
-- title:
--   $R\langle t\rangle$ is strictly henselian
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. If $R$ is local with separably closed residue field, then $R\langle t\rangle$ is a henselian local ring with separably closed residue field.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 155.1 (tag 04GN), p. 420. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.2 (tag 0AGU), p. 36. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation

open WeilConjectures WeilConjectures.Etale
open Polynomial
set_option autoImplicit false
universe u
open IsLocalRing
open WeilConjectures.Etale.Henselization

theorem Polynomial.henselianOrigin_strict
    (R : Type u) [CommRing R] [IsLocalRing R] [IsSepClosed (ResidueField R)] :
    HenselianLocalRing (henselianOrigin R) ∧
      IsSepClosed (ResidueField (henselianOrigin R)) := by sorry
