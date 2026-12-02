-- Prove2me | Theorems.hex_31.hex_6c.Thm_KumthekarGasarch2026_triangular_examples
-- name    : KumthekarGasarch2026.triangular_examples
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T09:03:39.941081+00:00
-- url     : https://prove2.me/theorems/316ce118-6c15-5fd1-8493-42a4de9b318f
-- title:
--   Instances: 49 and 85
-- statement:
--   $R_2\big(x-y=3\,\tfrac{z(z+1)}{2}\big)=49$ and $R_2\big(x-y=4\,\tfrac{z(z+1)}{2}\big)=85$.
-- source:
--   I. Kumthekar and W. Gasarch, Exact Rado Numbers for Polynomial Difference Equations, arXiv:2611.40205v1 (30 Nov 2026), https://arxiv.org/abs/2611.40205 p. 13, Section 5.4 (instances computed from the formula)

import Definitions.hex_c9.hex_88.Def_KumthekarGasarch2026_Defs
import Mathlib

namespace KumthekarGasarch2026
theorem triangular_examples:
    rado2 3 (fun z => z * (z + 1) / 2) = 49 ∧ rado2 4 (fun z => z * (z + 1) / 2) = 85 := by sorry
end KumthekarGasarch2026
