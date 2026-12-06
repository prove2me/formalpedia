-- Prove2me | Theorems.hex_1c.hex_34.Thm_GlobalTheory_Published_arMetric_of_arMix
-- name    : GlobalTheory.Published.arMetric_of_arMix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:05:10.323819+00:00
-- url     : https://prove2.me/theorems/1c344272-f749-5e67-9246-e71927ff6425
-- title:
--   Published: ar Metric of ar Mix
-- statement:
--   The Published construction uses the ar Metric of ar Mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithInterChangeOfMetricOfMixedInductive.lean#L51-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithInterChangeOfMetricOfMixedInductive.lean#L51-L62

import Mathlib
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_32.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithInterChangeOfMetricOfMixedInductive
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
open CategoryTheory AlgebraicGeometry MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.HermLB
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.arMetric_of_arMix : ArExists → ArMix → ArMetric := by sorry
