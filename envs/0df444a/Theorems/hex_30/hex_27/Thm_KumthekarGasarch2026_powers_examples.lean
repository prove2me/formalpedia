-- Prove2me | Theorems.hex_30.hex_27.Thm_KumthekarGasarch2026_powers_examples
-- name    : KumthekarGasarch2026.powers_examples
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:03:13.684737+00:00
-- url     : https://prove2.me/theorems/30273957-2257-5a9b-a483-38de097ddf11
-- title:
--   Instances: 27, 61, 117, 71
-- statement:
--   $R_2(x-y=2z^2)=27$, $R_2(x-y=3z^2)=61$, $R_2(x-y=4z^2)=117$, $R_2(x-y=2z^3)=71$.
-- source:
--   I. Kumthekar and W. Gasarch, Exact Rado Numbers for Polynomial Difference Equations, arXiv:2611.40205v1 (30 Nov 2026), https://arxiv.org/abs/2611.40205 p. 11, Section 5.1 (instances computed from the formula)

import Definitions.hex_c9.hex_88.Def_KumthekarGasarch2026_Defs
import Mathlib

namespace KumthekarGasarch2026
theorem powers_examples:
    rado2 2 (fun z => z ^ 2) = 27 ∧ rado2 3 (fun z => z ^ 2) = 61 ∧
    rado2 4 (fun z => z ^ 2) = 117 ∧ rado2 2 (fun z => z ^ 3) = 71 := by sorry
end KumthekarGasarch2026
