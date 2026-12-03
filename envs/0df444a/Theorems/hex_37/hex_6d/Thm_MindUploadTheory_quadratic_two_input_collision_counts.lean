-- Prove2me | Theorems.hex_37.hex_6d.Thm_MindUploadTheory_quadratic_two_input_collision_counts
-- name    : MindUploadTheory.quadratic_two_input_collision_counts
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:42:24.616331+00:00
-- url     : https://prove2.me/theorems/376d8a50-d659-5689-aefa-ab2be83def24
-- title:
--   Exact collision counts for two interventions in the quadratic-response benchmark
-- statement:
--   Consider 25 coefficient pairs $(a,b)\in\{-2,-1,0,1,2\}^2$ and the noiseless response $y_{a,b}(u)=au+bu^2$. For inputs $u,v$, let $C(u,v)$ count unordered pairs of distinct coefficient pairs giving identical readings at both inputs. Show that
--
--   $$C(1,1)=30\qquad\text{and}\qquad C(1,-1)=0.$$
--
--   This is an exact finite benchmark for choosing a second input. It does not assume noisy measurements or assert that the model identifies any biological circuit.
-- source:
--   https://github.com/yasufumi-nakata/mind-upload/blob/dda96aa4a9c0dd23a20d178ab84ca298f0020b9d/projects/theory/index.html (Which second input identifies both coefficients?)

import Mathlib
open scoped BigOperators

namespace MindUploadTheory

theorem quadratic_two_input_collision_counts :
    let response : Fin 25 → ℤ → ℤ := fun i u =>
      (((i.val / 5 : ℕ) : ℤ) - 2) * u + (((i.val % 5 : ℕ) : ℤ) - 2) * u^2
    let count : ℤ → ℤ → ℕ := fun u v =>
      ((Finset.univ : Finset (Fin 25 × Fin 25)).filter (fun p =>
        p.1 < p.2 ∧ response p.1 u = response p.2 u ∧
          response p.1 v = response p.2 v)).card
    count 1 1 = 30 ∧ count 1 (-1) = 0 := by sorry

end MindUploadTheory
