-- Prove2me | Theorems.hex_40.hex_7b.Thm_GlobalTheory_ZH_RatModel_isIntegrallyClosed_stalk_of_ringOn
-- name    : GlobalTheory.ZH.RatModel.isIntegrallyClosed_stalk_of_ringOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:27:39.317518+00:00
-- url     : https://prove2.me/theorems/407b1626-19aa-5de1-b4d7-09bac02151fe
-- title:
--   Rat Model: is Integrally Closed stalk of ring On
-- statement:
--   The Rat Model construction uses the is Integrally Closed stalk of ring On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsIntegrallyClosedStalkOfRingOn.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsIntegrallyClosedStalkOfRingOn.lean#L14-L28

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_e5.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIntegrallyClosedStalkOfRingOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}

theorem GlobalTheory.ZH.RatModel.isIntegrallyClosed_stalk_of_ringOn {U : M.Z.Opens} (hU : IsAffineOpen U) {z : M.Z} (hz : z ∈ U)
    (h : ∀ x : Ω, IsIntegral (M.ringOn U) x → x ∈ M.ringOn U) :
    IsIntegrallyClosed (M.Z.presheaf.stalk z) := by sorry
