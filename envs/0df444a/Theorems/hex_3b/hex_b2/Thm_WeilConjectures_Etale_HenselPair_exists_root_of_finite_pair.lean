-- Prove2me | Theorems.hex_3b.hex_b2.Thm_WeilConjectures_Etale_HenselPair_exists_root_of_finite_pair
-- name    : WeilConjectures.Etale.HenselPair.exists_root_of_finite_pair
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:40:55.134664+00:00
-- url     : https://prove2.me/theorems/3bb2a713-a6a2-577a-8fba-c55119f4f7cc
-- title:
--   Hensel's lemma for a finite algebra over a henselian pair
-- statement:
--   Let $(A,I)$ be a henselian pair and $B$ a finite $A$-algebra. For a monic $f\in B[X]$ and $a_0\in B$ with $f(a_0)\in IB$ and $f'(a_0)$ a unit modulo $IB$, there is a root $a$ of $f$ in $B$ with $a\equiv a_0\pmod{IB}$. Equivalently, $(B,IB)$ is henselian.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.8 (tag 09XK): $(B,IB)$ is henselian for $A\to B$ integral and $(A,I)$ henselian, p. 32. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial TensorProduct
universe u v
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] [Algebra A B]
  [Module.Finite A B]

theorem WeilConjectures.Etale.HenselPair.exists_root_of_finite_pair (I : Ideal A) [HenselianRing A I] (f : B[X]) (hf : f.Monic) (a₀ : B)
    (h₁ : f.eval a₀ ∈ I.map (algebraMap A B))
    (h₂ : IsUnit (Ideal.Quotient.mk (I.map (algebraMap A B))
      (f.derivative.eval a₀))) :
    ∃ a : B, f.IsRoot a ∧ a - a₀ ∈ I.map (algebraMap A B) := by sorry
