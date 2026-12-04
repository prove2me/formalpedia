-- Prove2me | Theorems.hex_30.hex_d3.Thm_GroundTheory_Global_Cyclotomic_isClosed_decompositionDegreeImageIn
-- name    : GroundTheory.Global.Cyclotomic.isClosed_decompositionDegreeImageIn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:30.207489+00:00
-- url     : https://prove2.me/theorems/30d35dbe-5734-5306-b78b-8e29545ccc94
-- title:
--   Cyclotomic: is Closed decomposition Degree Image In
-- statement:
--   The Cyclotomic construction uses the is Closed decomposition Degree Image In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/DegreeLift.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/DegreeLift.lean#L88-L91

import Mathlib
import Definitions.hex_15.hex_71.Def_GroundTheory_GlobalFields_GlobalReciprocity_PrimesAbove
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Cyclotomic
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract ProfiniteInteger
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (P : Ideal (𝓞 ℚ̄))

theorem GroundTheory.Global.Cyclotomic.isClosed_decompositionDegreeImageIn (L : IntermediateField ℚ ℚ̄) :
    IsClosed (decompositionDegreeImageIn P L : Set ℤ̂) := by sorry
