-- Prove2me | Theorems.hex_0f.hex_85.Thm_Fig8C_curv_chunk_0
-- name    : Fig8C.curv_chunk_0
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T15:56:26.933929+00:00
-- url     : https://prove2.me/theorems/0f85a0b3-2dea-556b-98d2-a8027cfa88cd
-- title:
--   Figure-eight curvature certificate: block 0
-- statement:
--   Running the verified interval integrator `run` of `Fig8Shooting_Checker` for 40 steps of length $h=\tau_0/400$, $\tau_0 = 6.32591398/12$, from the certificate box $X_{0}$ (data in `Fig8Shooting_Data`), with the curvature check `chkCurvBase` of `Fig8Shooting_Curv` on every a-priori box, succeeds and returns exactly $X_{1}$:
--   $$\mathrm{run}(X_{0}; 40) = \mathrm{some}\,X_{1}.$$
--   Together the ten blocks show that along the arc $[0,\tau_0]$ of the figure-eight the velocity--acceleration cross products of the bodies have fixed signs, which yields convexity of the lobes. The identity is a finite integer computation, proved by kernel evaluation.
-- source:
--   Kernel-checked step of the computer-assisted proof of the convexity of the figure-eight lobes (Fujiwara--Montgomery, Pacific J. Math. 219 (2005) 271-283, https://arxiv.org/abs/math/0405014)

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data
import Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv

open Fig8C

theorem Fig8C.curv_chunk_0 : run hd chkCurvBase 40 X0 = some X1 := by sorry
