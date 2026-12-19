-- Prove2me | Theorems.hex_01.hex_9a.Thm_QuadraticPST_growth
-- name    : QuadraticPST.growth
-- status  : Proved
-- author  : @frederico.cancado
-- created : 2026-12-19T01:49:33.408958+00:00
-- url     : https://prove2.me/theorems/019a61f8-f90f-5ccd-8366-8824e92cf1e7
-- title:
--   Optimal growth with or without the diameter condition
-- statement:
--   For each $d$ consider the connected simple graphs with adjacency perfect state transfer over distance exactly $d$ at some positive time. Let $n(d)$ and $m(d)$ minimize vertex and edge counts separately. For the original family and also for the subfamily with diameter exactly $d$,
--   $$
--   n(d)=\Theta(d^2),\qquad m(d)=\Theta(d^3).
--   $$
--   The estimates concern independent minima. They do not assert the existence of one graph minimizing both counts exactly.
-- source:
--   Cançado, Coutinho and Jung Spier (2026), Hexagon 2612.02692v1, p. 1, Theorem 1.1, asymptotic consequences. https://github.com/frederico-cancado/quadraticPST/blob/8f0e64b582368ae7b08c6829145a46536c97c645/Paper.lean#L163-L174

import Definitions.hex_a2.hex_06.Def_QuadraticPSTModels
open Matrix Finset Asymptotics Filter Topology
open QuadraticPST

theorem QuadraticPST.growth (across : Bool) :
    ((fun d : ℕ => (minV across d : ℝ)) =Θ[atTop] (fun d : ℕ => (d : ℝ)^2)) ∧
    ((fun d : ℕ => (minE across d : ℝ)) =Θ[atTop] (fun d : ℕ => (d : ℝ)^3)) := by sorry
