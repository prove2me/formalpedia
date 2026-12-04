-- Prove2me | Theorems.hex_3a.hex_c9.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T10:29:17.288036+00:00
-- url     : https://prove2.me/theorems/3ac92534-5b49-5acb-8c90-30a23d934119
-- title:
--   Kyprianou Chapter 8, Exercise 8.5 part (ii) (corrected v3)
-- statement:
--   For a spectrally negative Lévy process with Laplace exponent $\psi$ and $q$-scale family $W$, the difference quotient $(W^{(q)}(h) - W^{(q)}(0))/h$ converges in $\overline{\mathbb{R}}$ as $h \downarrow 0$ to: $2/\sigma^2$ in the unbounded-variation case with Gaussian coefficient $\sigma > 0$; $+\infty$ in the unbounded-variation case with $\sigma = 0$; $(\nu(-\infty,0) + q)/d^2$ in the bounded-variation case with finitely many jumps, where $d = \mathrm{bvDrift}(-a, \nu)$ is the effective drift; and $+\infty$ in the bounded-variation case with infinitely many jumps. This is the corrected form of `part_exercise8_5_ii_v2`, whose bounded-variation denominator used $\mathrm{bvDrift}(a, \nu)$ and is false as stated.
-- source:
--   Kyprianou, Fluctuations of Lévy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii).

import Definitions.hex_ab.hex_91.Def_Kyprianou_Ch08_StageCFoundation_E
set_option autoImplicit false

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3 : exercise8_5_ii_v3 := by
  sorry

end Kyprianou.Ch08.StageB
