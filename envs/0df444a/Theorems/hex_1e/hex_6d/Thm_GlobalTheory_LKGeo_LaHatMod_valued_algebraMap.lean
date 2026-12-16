-- Prove2me | Theorems.hex_1e.hex_6d.Thm_GlobalTheory_LKGeo_LaHatMod_valued_algebraMap
-- name    : GlobalTheory.LKGeo.LaHatMod.valued_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:40:36.150712+00:00
-- url     : https://prove2.me/theorems/1e6d5f28-1d9f-5a16-b6c0-48d1c23ba67a
-- title:
--   La Hat Mod: valued algebra Map
-- statement:
--   The La Hat Mod construction uses the valued algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCompletionEqLatticeVectorAddNsmul.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCompletionEqLatticeVectorAddNsmul.lean#L16-L18

import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_a7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKGeo GlobalTheory.LKGeo.LaHatMod
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct

theorem GlobalTheory.LKGeo.LaHatMod.valued_algebraMap (w : HeightOneSpectrum ℤ) (q : ℚ) :
    Valued.v (algebraMap ℚ (w.adicCompletion ℚ) q) = w.valuation ℚ q := by sorry
