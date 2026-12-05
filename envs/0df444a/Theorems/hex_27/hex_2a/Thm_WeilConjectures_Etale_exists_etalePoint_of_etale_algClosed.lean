-- Prove2me | Theorems.hex_27.hex_2a.Thm_WeilConjectures_Etale_exists_etalePoint_of_etale_algClosed
-- name    : WeilConjectures.Etale.exists_etalePoint_of_etale_algClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:09.598594+00:00
-- url     : https://prove2.me/theorems/272a97da-f608-5998-99ac-21587eb59414
-- title:
--   Every point of an étale algebra over an algebraically closed field is a rational point with étale section
-- statement:
--   Let $K$ be algebraically closed and $B$ finitely generated over $K$ with $\operatorname{Spec}B$ étale over $K$. Every point $s$ of $\operatorname{Spec}B$ is the image of $\operatorname{Spec}\varphi$ for some $K$-point $\varphi:B\to K$, and $\operatorname{Spec}\varphi$ is étale.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 10.143.4 (tag 00U3), p. 384. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.Etale.exists_etalePoint_of_etale_algClosed {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (h : Etale (Spec.map (CommRingCat.ofHom (algebraMap K B))))
    (s : Spec (.of B)) :
    ∃ φ : B →ₐ[K] K, Etale (Spec.map (CommRingCat.ofHom φ.toRingHom)) ∧
      s ∈ Set.range (Spec.map (CommRingCat.ofHom φ.toRingHom)).base := by sorry
