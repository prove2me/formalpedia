-- Prove2me | Theorems.hex_1a.hex_f2.Thm_P11_TwoModuliMinimum
-- name    : P11_TwoModuliMinimum
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:27:33.884002+00:00
-- url     : https://prove2.me/theorems/1af22030-2acf-576e-ae4a-ef7d76e06cd7
-- title:
--   The exact minimum maximum absolute coordinate is 80 for a fixed two-modulus problem
-- statement:
--   For integers x,y,z, let F = 2793131x − 1395030y − 1398101z. Both 255 and 127 divide F if and only if there are integers k,j with x−z = 15k and y−z = −200k + 2159j. Among triples satisfying these divisibility conditions and F ≠ 0, the minimum of max(|x|,|y|,|z|) is 80. It is attained at (71,80,−79), where F = 32385 × 6088 = 197159880.
-- source:
--   P11 fixed two-modulus integer calculation. The original lattice parametrization and box exclusion are combined with both directions of the bridge to the original coefficients.

import Definitions.hex_dd.hex_df.Def_P11_TwoModuliMinimumModel

theorem P11_TwoModuliMinimum : TwoModuliMinimum.Statement := by sorry
