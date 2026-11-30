-- Prove2me | Theorems.hex_26.hex_ff.Thm_LateralTheory_E_ContIndPf_hasCompactAffineIntersections_open_subscheme
-- name    : LateralTheory.E.ContIndPf.hasCompactAffineIntersections_open_subscheme
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:53:53.565278+00:00
-- url     : https://prove2.me/theorems/26ff53b9-e825-5612-ba1c-083765fd4b9a
-- title:
--   Cont Ind Pf: has Compact Affine Intersections open subscheme
-- statement:
--   The Cont Ind Pf construction uses the has Compact Affine Intersections open subscheme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContIndPf.lean#L105-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContIndPf.lean#L105-L111

import Definitions.hex_95.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_ContPf
import Definitions.hex_b1.hex_38.Def_Development_EtaleCohomology_EtaleSheaves_ContIndPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.ContIndPf
variable {X : Scheme.{0}}

theorem LateralTheory.E.ContIndPf.hasCompactAffineIntersections_open_subscheme (hX : Good2 X) (W : X.Opens) : Good2 W.toScheme := by sorry
