-- Prove2me | Theorems.hex_3d.hex_15.Thm_GlobalTheory_VB_isVB_of_retract
-- name    : GlobalTheory.VB.isVB_of_retract
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:20:41.368637+00:00
-- url     : https://prove2.me/theorems/3d15b71b-99c2-5cdf-82fd-e274b33a682b
-- title:
--   VB: is VB of retract
-- statement:
--   The VB construction uses the is VB of retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameOfProjective.lean#L76-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameOfProjective.lean#L76-L96

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory.Twist (resM resM_resM resM_self)

theorem GlobalTheory.VB.isVB_of_retract : ∀ (X : Scheme.{0}) [IsIntegral X] (F G : X.Modules) (i : G ⟶ F)
    (q : F ⟶ G) (r : ℕ), i ≫ q = 𝟙 G → IsVB F r → IsVB G (genRank G) := by sorry
