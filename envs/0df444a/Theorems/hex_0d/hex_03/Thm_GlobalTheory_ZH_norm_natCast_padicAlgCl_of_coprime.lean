-- Prove2me | Theorems.hex_0d.hex_03.Thm_GlobalTheory_ZH_norm_natCast_padicAlgCl_of_coprime
-- name    : GlobalTheory.ZH.norm_natCast_padicAlgCl_of_coprime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:30:38.31489+00:00
-- url     : https://prove2.me/theorems/0d031101-8c1e-58a7-af9c-9cc5d9c11f78
-- title:
--   ZH: norm nat Cast padic Alg Cl of coprime
-- statement:
--   The ZH construction uses the norm nat Cast padic Alg Cl of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L798-L800
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L798-L800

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
open NumberField
variable (K : Type) [Field K] [NumberField K] (n : ℕ)

theorem GlobalTheory.ZH.norm_natCast_padicAlgCl_of_coprime (p : ℕ) [Fact p.Prime] {m : ℕ} (h : p.Coprime m) :
    ‖(m : PadicAlgCl p)‖ = 1 := by sorry
