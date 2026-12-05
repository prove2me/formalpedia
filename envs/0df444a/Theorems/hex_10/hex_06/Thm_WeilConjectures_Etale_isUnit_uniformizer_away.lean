-- Prove2me | Theorems.hex_10.hex_06.Thm_WeilConjectures_Etale_isUnit_uniformizer_away
-- name    : WeilConjectures.Etale.isUnit_uniformizer_away
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:49.704954+00:00
-- url     : https://prove2.me/theorems/10064b6c-ce62-5d96-86d5-9f269c3dcb45
-- title:
--   $\pi_B$ is invertible in $R_1[1/\pi]$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. If $e\neq0$, the image of $\pi_B$ in $R_1[1/\pi]$ is a unit.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open Polynomial TensorProduct
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "R₁" => B ⊗[A] O₁
include hw

theorem WeilConjectures.Etale.isUnit_uniformizer_away (he : e ≠ 0) :
    IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π)) ((algebraMap B R₁) πB)) := by sorry
