-- Prove2me | Theorems.hex_31.hex_c0.Thm_HeisenbergSU3Chasms_ppt_complex_partial_transpose_identity
-- name    : HeisenbergSU3Chasms.ppt_complex_partial_transpose_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:00:36.857212+00:00
-- url     : https://prove2.me/theorems/31c0536e-10aa-5dff-873b-f378240f2d65
-- title:
--   Ppt complex partial transpose identity: Genuine bipartite complex partial-transpose identity on `Q(i)^M x Q(i)^D` (Theorem 5.1(2)):
-- statement:
--   Genuine bipartite complex partial-transpose identity on `Q(i)^M x Q(i)^D` (Theorem 5.1(2)):
--       For ANY complex operator `Q : Nat -> Nat -> Nat -> Nat -> QComplex` on `C^M x C^D` and ANY
--       product vector `x x psi`, swapping the second-subsystem indices `(a, b) |-> (b, a)` in `Q`
--       (partial transpose `Q^{T_B}`) equals replacing `psi` with its complex conjugate `bar(psi)`:
--       `Re((x x psi)^H Q^{T_B} (x x psi)) = Re((x x bar(psi))^H Q (x x bar(psi)))`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.ppt_complex_partial_transpose_identity` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L535-L558

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.ppt_complex_partial_transpose_identity (M D : Nat)
    (Q : Nat → Nat → Nat → Nat → QComplex) (x psi : Nat → QComplex) :
    let termTB (i j a b : Nat) : Rat :=
      (qcMul (qcConj (qcMul (x i) (psi a))) (qcMul (Q i b j a) (qcMul (x j) (psi b)))).re
    let termConj (i j a b : Nat) : Rat :=
      (qcMul (qcConj (qcMul (x i) (qcConj (psi a)))) (qcMul (Q i a j b) (qcMul (x j) (qcConj (psi b))))).re
    sumN M (fun i => sumN M (fun j => sumN D (fun a => sumN D (fun b => termTB i j a b)))) =
    sumN M (fun i => sumN M (fun j => sumN D (fun a => sumN D (fun b => termConj i j a b)))) := by sorry
