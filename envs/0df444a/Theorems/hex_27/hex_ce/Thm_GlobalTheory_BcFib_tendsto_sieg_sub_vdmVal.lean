-- Prove2me | Theorems.hex_27.hex_ce.Thm_GlobalTheory_BcFib_tendsto_sieg_sub_vdmVal
-- name    : GlobalTheory.BcFib.tendsto_sieg_sub_vdmVal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T13:34:07.861003+00:00
-- url     : https://prove2.me/theorems/27ce1880-dbb3-5e79-9827-bce4cdfc7959
-- title:
--   Bc Fib: tendsto sieg sub vdm Val
-- statement:
--   The Bc Fib construction uses the tendsto sieg sub vdm Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelVandermondeLimitVolume.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelVandermondeLimitVolume.lean#L49-L56

import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_a6.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportionalStatement
import Definitions.hex_0d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestClassSelfIntersection
import Definitions.hex_5a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeVandermondeSumStatement
import Definitions.hex_90.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeChernCurveClassStatement
import Definitions.hex_55.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelVandermondeLimitVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR
open GlobalTheory GlobalTheory.BcFib

theorem GlobalTheory.BcFib.tendsto_sieg_sub_vdmVal : Hypotheses2 → HypothesesH → RegularAlteration → GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.Ch2HodgeVanishes →
    OnObj fun _ O _ _ _ _ => Tendsto (fun R : ℝ => sieg O.Y ∅ R - vdmVal O.Y R) atTop (𝓝 (O.Y.vol * bcFl O.Y)) := by sorry
