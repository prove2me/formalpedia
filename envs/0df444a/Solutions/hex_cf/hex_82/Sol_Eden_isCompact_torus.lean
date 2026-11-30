-- Prove2me | solution 1 for Eden.isCompact_torus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:13:25.597852+00:00
-- url     : https://prove2.me/submissions/c478ec13-11e0-4ef4-9b84-344c6296ab66

import Definitions.hex_51.hex_0c.Def_Eden_RadialDynamics
import Definitions.hex_b3.hex_52.Def_Eden_Evolution
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Definitions.hex_df.hex_a5.Def_Eden_InvariantSets
import Theorems.hex_f2.hex_04.Thm_Eden_torus_subset_attractor
import Theorems.hex_e9.hex_c7.Thm_Eden_isClosed_torus
import Theorems.hex_2c.hex_3b.Thm_Eden_isCompact_attractor

set_option autoImplicit true
noncomputable section
open Eden
namespace Eden
theorem _root_.solution : IsCompact torus :=
  isCompact_attractor.of_isClosed_subset isClosed_torus torus_subset_attractor
end Eden
