-- Prove2me | Theorems.hex_30.hex_1a.Thm_WeilConjectures_Etale_pow_tmul_one_eq
-- name    : WeilConjectures.Etale.pow_tmul_one_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:53.977461+00:00
-- url     : https://prove2.me/theorems/301a043a-8e4b-51ca-a526-43e2b8ad74d2
-- title:
--   $y^d\otimes1=1\otimes\pi_Bt$ in $S$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. In $S$, $y^d\otimes1=1\otimes\pi_Bt$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_05.hex_27.Def_WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)
local notation "A₁" => AdjoinRoot (X ^ e - C π)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "B'" => AdjoinRoot (X ^ e - C (w : B))

theorem WeilConjectures.Etale.pow_tmul_one_eq :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    (AdjoinRoot.root (X ^ (e * d) - C π) ^ d) ⊗ₜ[A₁] (1 : B') =
      (1 : O₁) ⊗ₜ[A₁] (AdjoinRoot.of (X ^ e - C (w : B)) πB * AdjoinRoot.root _) := by sorry
