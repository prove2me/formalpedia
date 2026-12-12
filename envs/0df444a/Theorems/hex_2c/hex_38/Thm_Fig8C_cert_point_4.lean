-- Prove2me | Theorems.hex_2c.hex_38.Thm_Fig8C_cert_point_4
-- name    : Fig8C.cert_point_4
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T15:18:31.098834+00:00
-- url     : https://prove2.me/theorems/2c388a00-622a-5f30-81cc-542651846537
-- title:
--   Figure-eight certificate: point run 4
-- statement:
--   Running the verified interval integrator `run` (from `Fig8Shooting_Checker`) for 100 steps of length $h = \tau_0/400$, $\tau_0 = 6.32591398/12$, starting from the box `Ph2` succeeds and returns exactly the box `Ppt2` (data in `Fig8Shooting_Data`):
--   $$\mathrm{run}(\mathtt{Ph2}; 100) = \mathrm{some}\,\mathtt{Ppt2}.$$
--   Steps $1$–$4$ carry the trajectory of the centre of the shooting-parameter box from $t=0$ to $t=\tau_0$; together they give a tight enclosure of the shooting map at the centre, used in the Krawczyk test. The identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the computer-assisted existence proof of the figure-eight (Chenciner--Montgomery, Annals of Math. 152 (2000) 881-901, https://arxiv.org/abs/math/0011268); certificate method after Kapela--Zgliczyński, Nonlinearity 16 (2003) 1899-1918

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

theorem Fig8C.cert_point_4 : run hd (fun _ => true) 100 Ph2 = some Ppt2 := by sorry
