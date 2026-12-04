-- Prove2me | Theorems.hex_18.hex_64.Thm_GlobalTheory_ProperPoints_tendsto_stdPart
-- name    : GlobalTheory.ProperPoints.tendsto_stdPart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:12.786209+00:00
-- url     : https://prove2.me/theorems/1864c328-9b80-5098-8f6f-dc76cab7c385
-- title:
--   Proper Points: tendsto std Part
-- statement:
--   The Proper Points construction uses the tendsto std Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompactSpacePts.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompactSpacePts.lean#L89-L90

import Mathlib
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_a9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactSpacePts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Points
open GlobalTheory GlobalTheory.ProperPoints
variable {I F : Type} [NormedField F] (𝒰 : Ultrafilter I)
variable [ProperSpace F]

theorem GlobalTheory.ProperPoints.tendsto_stdPart (a : bddRing 𝒰 F) (f : I → F) (hf : (a : (𝒰 : Filter I).Germ F) = f) :
    Tendsto f 𝒰 (𝓝 (stdPart 𝒰 F a)) := by sorry
