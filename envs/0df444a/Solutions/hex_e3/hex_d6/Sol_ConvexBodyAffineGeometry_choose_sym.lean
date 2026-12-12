-- Prove2me | solution 1 for ConvexBodyAffineGeometry.choose_sym
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:48:30.883972+00:00
-- url     : https://prove2.me/submissions/62e81333-1b5f-4ac1-9913-bb12a0df047e

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_27.hex_32.Thm_ConvexBodyAffineGeometry_choose_sym_aux

open ConvexBodyAffineGeometry

theorem solution : ∀ N r, r ≤ N → choose N r = choose N (N - r) :=
  choose_sym_aux
