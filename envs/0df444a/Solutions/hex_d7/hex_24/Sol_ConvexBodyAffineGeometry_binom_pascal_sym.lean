-- Prove2me | solution 1 for ConvexBodyAffineGeometry.binom_pascal_sym
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:47:29.636186+00:00
-- url     : https://prove2.me/submissions/0a563ddf-d1cf-43d9-ad0d-0b6ec6245272

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_69.hex_1c.Thm_ConvexBodyAffineGeometry_choose_base_laws
import Theorems.hex_27.hex_32.Thm_ConvexBodyAffineGeometry_choose_sym_aux

open ConvexBodyAffineGeometry

theorem solution :
    (∀ n, choose n 0 = 1) ∧
    (∀ n, choose n n = 1) ∧
    (∀ n k, n < k → choose n k = 0) ∧
    (∀ N r, r ≤ N → choose N r = choose N (N - r)) :=
  ⟨choose_base_laws.1, choose_base_laws.2.1, choose_base_laws.2.2, choose_sym_aux⟩
