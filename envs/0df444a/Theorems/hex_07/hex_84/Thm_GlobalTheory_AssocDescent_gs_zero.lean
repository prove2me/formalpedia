-- Prove2me | Theorems.hex_07.hex_84.Thm_GlobalTheory_AssocDescent_gs_zero
-- name    : GlobalTheory.AssocDescent.gs_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:15:18.85994+00:00
-- url     : https://prove2.me/theorems/0784b1c1-2a03-52b7-b5df-6f6eebc00f32
-- title:
--   Assoc Descent: gs zero
-- statement:
--   The Assoc Descent construction uses the gs zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LbIsoOfAssociatedGermsFlat.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LbIsoOfAssociatedGermsFlat.lean#L27-L28

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_2f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoOfAssociatedGermsFlat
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AssocDescent
variable {X Y : Scheme.{0}}

theorem GlobalTheory.AssocDescent.gs_zero (x : X) (U : X.Opens) (h : x ∈ U) : gs (𝟙 X) x U 0 = 0 := by sorry
