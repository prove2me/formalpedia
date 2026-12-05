-- Prove2me | Theorems.hex_2a.hex_fa.Thm_WeilConjectures_Etale_genericInvS_tmul
-- name    : WeilConjectures.Etale.genericInvS_tmul
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:39:00.986175+00:00
-- url     : https://prove2.me/theorems/2afa77e8-9acd-5033-a57b-e2613c57b74d
-- title:
--   `genericInvS` on pure tensors
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. Given $\pi_B$ invertible in $R_1[1/\pi]$ (hypothesis `hπB`), `genericInvS` sends $o\otimes b$ to `genericInvO₁`$(o)\cdot$`genericInvB'`$(b)$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_22.hex_d4.Def_WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy1
import Mathlib

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "B'" => AdjoinRoot (X ^ e - C (w : B))
local notation "R₁" => B ⊗[A] O₁

theorem WeilConjectures.Etale.genericInvS_tmul (hπB : IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      ((algebraMap B R₁) πB))) (o : O₁) (b : B') :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    genericInvS π πB e d w hw hπB (o ⊗ₜ b) =
      genericInvO₁ π e d o * genericInvB' π πB e d w hw hπB b := by sorry
