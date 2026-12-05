-- Prove2me | Theorems.hex_05.hex_63.Thm_WeilConjectures_Etale_isIntegral_adjoinRootPowMap
-- name    : WeilConjectures.Etale.isIntegral_adjoinRootPowMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:47.78779+00:00
-- url     : https://prove2.me/theorems/05633fa9-d947-5ac5-b39e-8d15d289edbc
-- title:
--   $O_1$ is integral over $A_1$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. For $d>0$, $O_1$ is integral over $A_1$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_05.hex_27.Def_WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct

theorem WeilConjectures.Etale.isIntegral_adjoinRootPowMap {A : Type*} [CommRing A] (π : A) (e d : ℕ) (hd : 0 < d) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    Algebra.IsIntegral (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ (e * d) - C π)) := by sorry
