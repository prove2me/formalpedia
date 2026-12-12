-- Prove2me | Theorems.hex_3f.hex_a3.Thm_Fig8C_demo_chunk_5
-- name    : Fig8C.demo_chunk_5
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T20:00:35.997139+00:00
-- url     : https://prove2.me/theorems/3fa3860d-6b6e-57a1-9d01-c8a12d82bee1
-- title:
--   Figure-eight vs demo curve: block 5
-- statement:
--   Let $X_{5}$ be the box of the figure-eight shooting certificate after $200$ integration steps (`Fig8Shooting_Data`), and let $A_{5}, B_{5}, C_{5}$ be enclosures of $(\cos, \sin)$ of the angles $(2\cdot200+1)\alpha$, $(1599-2\cdot200)\alpha$, $(1601+2\cdot200)\alpha$ with $\alpha = \pi/4800$ (`Fig8Shooting_Demo`). Running `runD` for 40 steps of length $h = \tau_0/400$, $\tau_0 = 6.32591398/12$, which checks on every a-priori box that the three bodies are within $1/100$ of the demo curve at the cursor angles, succeeds and returns exactly the next block's data:
--   $$\mathrm{runD}(X_{5}, A_{5}, B_{5}, C_{5}; 40) = \mathrm{some}\,(X_{6}, A_{6}, B_{6}, C_{6}).$$
--   This is one of ten blocks used to prove that the figure-eight stays within 1/100 of the demo curve; the identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the own computer-assisted comparison of the figure-eight with https://dangries.com/rectangleworld/demos/nBody/

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

theorem Fig8C.demo_chunk_5 : runD hd 40 X5 DA5 DB5 DC5 = some (X6, DA6, DB6, DC6) := by sorry
