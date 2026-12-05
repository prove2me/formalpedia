-- Prove2me | Theorems.hex_36.hex_7d.Thm_WeilConjectures_Etale_etale_adjoin_root_of_isUnit
-- name    : WeilConjectures.Etale.etale_adjoin_root_of_isUnit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:49.689058+00:00
-- url     : https://prove2.me/theorems/367d3b0d-667f-5d24-9abf-1c52764a48ab
-- title:
--   Adjoining an n-th root of a unit to a normal domain
-- statement:
--   Let $E$ be a noetherian integrally closed domain inside a field $F_2$, $n$ invertible in $E$, $u\in E$ a unit and $w\in F_2$ with $w^n=u$. Then $E[w]$ is finite étale over $E$, noetherian and integrally closed.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 163.9 (tag 033C), p. 454. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial

theorem WeilConjectures.Etale.etale_adjoin_root_of_isUnit (E F₂ : Type) [CommRing E] [IsDomain E] [IsIntegrallyClosed E]
    [IsNoetherianRing E] [Field F₂] [Algebra E F₂] [FaithfulSMul E F₂] (n : ℕ)
    (hn : IsUnit (n : E)) (u : E) (hu : IsUnit u) (w : F₂) (hw : w ^ n = algebraMap E F₂ u) :
    Algebra.Etale E (Algebra.adjoin E {w}) ∧ Module.Finite E (Algebra.adjoin E {w}) ∧
      IsNoetherianRing (Algebra.adjoin E {w}) ∧ IsIntegrallyClosed (Algebra.adjoin E {w}) := by sorry
