-- Prove2me | Theorems.hex_1e.hex_d9.Thm_WeilConjectures_Etale_tensorToBaseChange_tmul
-- name    : WeilConjectures.Etale.tensorToBaseChange_tmul
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:19.177906+00:00
-- url     : https://prove2.me/theorems/1ed95e00-e470-525c-b06f-7a04f3ddc09f
-- title:
--   `tensorToBaseChange` on pure tensors
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. For $b\in B$ and $o\in O_1$, `tensorToBaseChange` sends $b\otimes o$ to $o\otimes b$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_d9.Def_WeilConjectures_Etale_TensorToBaseChange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)
local notation "A₁" => AdjoinRoot (X ^ e - C π)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)

theorem WeilConjectures.Etale.tensorToBaseChange_tmul (b : B) (o : O₁) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    tensorToBaseChange π πB e d w hw (b ⊗ₜ o) = o ⊗ₜ[A₁] (AdjoinRoot.of (X ^ e - C (w : B)) b) := by sorry
