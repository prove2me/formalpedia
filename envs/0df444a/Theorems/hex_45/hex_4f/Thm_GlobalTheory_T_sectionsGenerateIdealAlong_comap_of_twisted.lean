-- Prove2me | Theorems.hex_45.hex_4f.Thm_GlobalTheory_T_sectionsGenerateIdealAlong_comap_of_twisted
-- name    : GlobalTheory.T.sectionsGenerateIdealAlong_comap_of_twisted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:40:41.304196+00:00
-- url     : https://prove2.me/theorems/454f334f-5d21-50cc-b038-c081706c8084
-- title:
--   T: sections Generate Ideal Along comap of twisted
-- statement:
--   The T construction uses the sections Generate Ideal Along comap of twisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SectionsGenerateIdealAlongComapOfTwistedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SectionsGenerateIdealAlongComapOfTwistedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsGenerateIdealAlongComapOfTwisted
import Mathlib
import Definitions.hex_25.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratesAlong
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsGenerateIdealAlongComapOfTwistedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.ProjBlowup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sectionsGenerateIdealAlong_comap_of_twisted : ∀ (X W : Scheme.{0}) (J : X.IdealSheafData) (L : LB X) (m : ℕ) (σ : Fin (m + 1) → L.Sec) (g : W ⟶ X), Generates J σ → GeneratesAlong (J.comap g) σ g := by sorry
