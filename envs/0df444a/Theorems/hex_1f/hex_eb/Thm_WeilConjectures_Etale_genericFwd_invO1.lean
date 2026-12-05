-- Prove2me | Theorems.hex_1f.hex_eb.Thm_WeilConjectures_Etale_genericFwd_invO1
-- name    : WeilConjectures.Etale.genericFwd_invO1
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:12.885825+00:00
-- url     : https://prove2.me/theorems/1febce74-671c-5635-afd8-8b3c54580fd3
-- title:
--   `genericFwd` after `genericInvO₁`
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. For $o\in O_1$, `genericFwd` applied to `genericInvO₁`$(o)$ is the image of $o\otimes1$ in $S[1/\pi]$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_a7.hex_d6.Def_WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy2
import Mathlib

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)
local notation "A₁" => AdjoinRoot (X ^ e - C π)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "B'" => AdjoinRoot (X ^ e - C (w : B))

theorem WeilConjectures.Etale.genericFwd_invO1 (o : O₁) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    genericFwd π πB e d w hw (genericInvO₁ π e d o) =
      algebraMap (O₁ ⊗[A₁] B') (Localization.Away (algebraMap A (O₁ ⊗[A₁] B') π))
        (o ⊗ₜ[A₁] (1 : B')) := by sorry
