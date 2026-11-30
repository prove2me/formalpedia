-- Prove2me | Theorems.hex_33.hex_84.Thm_LateralTheory_E_ContIndPf_image_le_range
-- name    : LateralTheory.E.ContIndPf.image_le_range
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:46.906442+00:00
-- url     : https://prove2.me/theorems/33840e5b-4242-5df5-bd1d-f7cf5ffdb3e9
-- title:
--   Cont Ind Pf: image le range
-- statement:
--   The Cont Ind Pf construction uses the image le range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContIndPf.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContIndPf.lean#L57-L59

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

theorem LateralTheory.E.ContIndPf.image_le_range {Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f] (A : Y.Opens) : f ''ᵁ A ≤ f.opensRange := by sorry
