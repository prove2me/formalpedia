-- Prove2me | Theorems.hex_1a.hex_6f.Thm_PositivityTheory_ResPlug_WeightsCompactStabilizer_biUnion_union_congr
-- name    : PositivityTheory.ResPlug.WeightsCompactStabilizer.biUnion_union_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:21:48.542518+00:00
-- url     : https://prove2.me/theorems/1a6f109e-5f01-56f7-ab2f-4664ee6c6742
-- title:
--   Weights Compact Stabilizer: bi Union union congr
-- statement:
--   The Weights Compact Stabilizer construction uses the bi Union union congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/PrincipalisationCharZeroBotOfEff.lean#L63-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/PrincipalisationCharZeroBotOfEff.lean#L63-L79

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_05.hex_79.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_e3.hex_71.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_SupportStrictTransformUnion
import Definitions.hex_90.hex_47.Def_Development_ResolutionOfSingularities_HasSimpleNormalCrossingsOfInStrictNormalCrossing
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PrincipalisationOfCharZero
import Definitions.hex_09.hex_a3.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_ExistsFinsetComapProdIdealEqSpanProdCoord
import Definitions.hex_27.hex_e9.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_FromResIso
import Definitions.hex_ff.hex_c8.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_FromResSnc
import Definitions.hex_b1.hex_96.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationCharZeroBotOfEff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.WeightsCompactStabilizer
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup FunctorialResolution

theorem PositivityTheory.ResPlug.WeightsCompactStabilizer.biUnion_union_congr {α β : Type*} (L : List α) (A B : α → Set β) (C : Set β)
    (h : ∀ D, A D ∪ C = B D ∪ C) : (⋃ D ∈ L, A D) ∪ C = (⋃ D ∈ L, B D) ∪ C := by sorry
