-- Prove2me | Theorems.hex_3d.hex_eb.Thm_WeilConjectures_Etale_genericFwd_comp_invB_prime
-- name    : WeilConjectures.Etale.genericFwd_comp_invB_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:10.603395+00:00
-- url     : https://prove2.me/theorems/3deb900d-f8ef-5bc6-a9bd-bb3ce9e51e8a
-- title:
--   `genericFwd` after `genericInvB'`
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. Given $\pi_B$ invertible in $R_1[1/\pi]$ (hypothesis `hπB`), `genericFwd` composed with `genericInvB'` is the map $B'\to S[1/\pi]$, $b'\mapsto$ image of $1\otimes b'$.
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
local notation "R₁" => B ⊗[A] O₁

theorem WeilConjectures.Etale.genericFwd_comp_invB_prime (hπB : IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      ((algebraMap B R₁) πB))) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    (genericFwd π πB e d w hw).comp (genericInvB' π πB e d w hw hπB) =
      (algebraMap (O₁ ⊗[A₁] B') (Localization.Away (algebraMap A (O₁ ⊗[A₁] B') π))).comp
        (Algebra.TensorProduct.includeRight (R := A₁) (A := O₁) (B := B')).toRingHom := by sorry
