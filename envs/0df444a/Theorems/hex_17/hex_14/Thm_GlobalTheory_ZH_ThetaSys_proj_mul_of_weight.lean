-- Prove2me | Theorems.hex_17.hex_14.Thm_GlobalTheory_ZH_ThetaSys_proj_mul_of_weight
-- name    : GlobalTheory.ZH.ThetaSys.proj_mul_of_weight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:47:11.277053+00:00
-- url     : https://prove2.me/theorems/17148f94-e1ae-593b-8ea3-41d4823380d4
-- title:
--   Theta Sys: proj mul of weight
-- statement:
--   The Theta Sys construction uses the proj mul of weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L211-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L211-L222

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open GlobalTheory.ZH.ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable {S}
variable (S)
variable {S}

theorem GlobalTheory.ZH.ThetaSys.proj_mul_of_weight [IsDomain o] {T : AddSubgroup S.Gam} (c c₀ : T →+ ZMod S.N) {K : Type}
    {B : Matrix S.J K o} (hB : ∀ t : T, S.ρ t * B = S.psi (c₀ t) • B) :
    S.proj T c * B = if c = c₀ then B else 0 := by sorry
