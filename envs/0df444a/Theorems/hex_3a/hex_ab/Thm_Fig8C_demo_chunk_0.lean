-- Prove2me | Theorems.hex_3a.hex_ab.Thm_Fig8C_demo_chunk_0
-- name    : Fig8C.demo_chunk_0
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T20:00:36.808479+00:00
-- url     : https://prove2.me/theorems/3aab2c2d-105b-5fd6-b241-111d62c57194
-- title:
--   Figure-eight vs demo curve: block 0
-- statement:
--   Let $X_{0}$ be the box of the figure-eight shooting certificate after $0$ integration steps (`Fig8Shooting_Data`), and let $A_{0}, B_{0}, C_{0}$ be enclosures of $(\cos, \sin)$ of the angles $(2\cdot0+1)\alpha$, $(1599-2\cdot0)\alpha$, $(1601+2\cdot0)\alpha$ with $\alpha = \pi/4800$ (`Fig8Shooting_Demo`). Running `runD` for 40 steps of length $h = \tau_0/400$, $\tau_0 = 6.32591398/12$, which checks on every a-priori box that the three bodies are within $1/100$ of the demo curve at the cursor angles, succeeds and returns exactly the next block's data:
--   $$\mathrm{runD}(X_{0}, A_{0}, B_{0}, C_{0}; 40) = \mathrm{some}\,(X_{1}, A_{1}, B_{1}, C_{1}).$$
--   This is one of ten blocks used to prove that the figure-eight stays within 1/100 of the demo curve; the identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the own computer-assisted comparison of the figure-eight with https://dangries.com/rectangleworld/demos/nBody/

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

theorem Fig8C.demo_chunk_0 : runD hd 40 X0 A0 B0 C0 = some (X1, DA1, DB1, DC1) := by sorry
