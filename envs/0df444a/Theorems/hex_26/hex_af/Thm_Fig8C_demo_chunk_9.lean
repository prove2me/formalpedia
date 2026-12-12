-- Prove2me | Theorems.hex_26.hex_af.Thm_Fig8C_demo_chunk_9
-- name    : Fig8C.demo_chunk_9
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T20:00:36.944202+00:00
-- url     : https://prove2.me/theorems/26af4ac0-6cb7-5440-bbcc-677126a7c440
-- title:
--   Figure-eight vs demo curve: block 9
-- statement:
--   Let $X_{9}$ be the box of the figure-eight shooting certificate after $360$ integration steps (`Fig8Shooting_Data`), and let $A_{9}, B_{9}, C_{9}$ be enclosures of $(\cos, \sin)$ of the angles $(2\cdot360+1)\alpha$, $(1599-2\cdot360)\alpha$, $(1601+2\cdot360)\alpha$ with $\alpha = \pi/4800$ (`Fig8Shooting_Demo`). Running `runD` for 40 steps of length $h = \tau_0/400$, $\tau_0 = 6.32591398/12$, which checks on every a-priori box that the three bodies are within $1/100$ of the demo curve at the cursor angles, succeeds and returns exactly the next block's data:
--   $$\mathrm{runD}(X_{9}, A_{9}, B_{9}, C_{9}; 40) = \mathrm{some}\,(X_{10}, A_{10}, B_{10}, C_{10}).$$
--   This is one of ten blocks used to prove that the figure-eight stays within 1/100 of the demo curve; the identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the own computer-assisted comparison of the figure-eight with https://dangries.com/rectangleworld/demos/nBody/

import Definitions.hex_b4.hex_56.Def_Fig8Shooting_Demo

open Fig8C

theorem Fig8C.demo_chunk_9 : runD hd 40 X9 DA9 DB9 DC9 = some (X10, DA10, DB10, DC10) := by sorry
