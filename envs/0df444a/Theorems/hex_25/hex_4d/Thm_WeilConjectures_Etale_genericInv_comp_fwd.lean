-- Prove2me | Theorems.hex_25.hex_4d.Thm_WeilConjectures_Etale_genericInv_comp_fwd
-- name    : WeilConjectures.Etale.genericInv_comp_fwd
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:28.601155+00:00
-- url     : https://prove2.me/theorems/254d7f15-415a-50ed-bfb9-56a1864bfaaa
-- title:
--   `genericInv` is a left inverse of `genericFwd`
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. Given $\pi_B$ invertible in $R_1[1/\pi]$ (hypothesis `hπB`), `genericInv` ∘ `genericFwd` is the identity of $R_1[1/\pi]$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_a7.hex_d6.Def_WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy2
import Definitions.hex_6a.hex_15.Def_WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy3
import Mathlib

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "R₁" => B ⊗[A] O₁

theorem WeilConjectures.Etale.genericInv_comp_fwd (hπB : IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      ((algebraMap B R₁) πB))) :
    (genericInv π πB e d w hw hπB).comp (genericFwd π πB e d w hw) = RingHom.id _ := by sorry
