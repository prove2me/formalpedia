-- Prove2me | Theorems.hex_01.hex_ac.Thm_LateralTheory_E_ContIndPf_good_open
-- name    : LateralTheory.E.ContIndPf.good_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:53:56.849135+00:00
-- url     : https://prove2.me/theorems/01acc77a-ebd7-508e-95b9-54f54e9e3357
-- title:
--   Cont Ind Pf: good open
-- statement:
--   The Cont Ind Pf construction uses the good open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContIndPf.lean#L93-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContIndPf.lean#L93-L94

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

theorem LateralTheory.E.ContIndPf.good_open (hX : Good X) (W : X.Opens) : Good W.toScheme := by sorry
