-- Prove2me | Theorems.hex_3e.hex_af.Thm_P2M_GlobalTheory_ZH_ThetaSys_Test___eq_546fa7c72b2b
-- name    : P2M_GlobalTheory_ZH_ThetaSys_Test___eq_546fa7c72b2b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:33.423356+00:00
-- url     : https://prove2.me/theorems/3eaf868e-2a3e-5851-9111-55067bdbe735
-- title:
--   P2 M Global Theory ZH Theta Sys Test   eq 546fa7c72b2b: P2 M Global Theory ZH Theta Sys Test   eq 546fa7c72b2b
-- statement:
--   The P2 M Global Theory ZH Theta Sys Test   eq 546fa7c72b2b construction uses the P2 M Global Theory ZH Theta Sys Test   eq 546fa7c72b2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L345-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L345-L345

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
variable (S)
open GlobalTheory.ZH.ThetaSys.Test
variable {S} {p : ℕ} [Fact p.Prime] {y : S.R →+* PadicAlgCl p} (τ : S.Test p y)

theorem P2M_GlobalTheory_ZH_ThetaSys_Test___eq_546fa7c72b2b (τ' : S.Test p y) : τ.δ = τ'.δ := by sorry

alias «GlobalTheory».«ZH».«ThetaSys».«Test».«δ_eq» := P2M_GlobalTheory_ZH_ThetaSys_Test___eq_546fa7c72b2b
