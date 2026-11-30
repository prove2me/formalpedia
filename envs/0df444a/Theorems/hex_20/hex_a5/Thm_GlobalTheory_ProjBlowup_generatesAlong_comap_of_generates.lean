-- Prove2me | Theorems.hex_20.hex_a5.Thm_GlobalTheory_ProjBlowup_generatesAlong_comap_of_generates
-- name    : GlobalTheory.ProjBlowup.generatesAlong_comap_of_generates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:15:24.867872+00:00
-- url     : https://prove2.me/theorems/20a504ce-2dd3-4a60-b9a8-fab459aabf6c
-- title:
--   Proj Blowup: generates Along comap of generates
-- statement:
--   The Proj Blowup construction uses the generates Along comap of generates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SectionsGenerateIdealAlongComapOfTwisted.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SectionsGenerateIdealAlongComapOfTwisted.lean#L89-L91

import Mathlib
import Definitions.hex_25.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratesAlong
import Definitions.hex_d3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsGenerateIdealAlongComapOfTwisted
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.ProjBlowup
variable {X W : Scheme.{0}} {L : LB X} {m : ℕ}

theorem GlobalTheory.ProjBlowup.generatesAlong_comap_of_generates (X W : Scheme.{0}) (J : X.IdealSheafData) (L : LB X) (m : ℕ)
    (σ : Fin (m + 1) → L.Sec) (g : W ⟶ X) (hJ : Generates J σ) : GeneratesAlong (J.comap g) σ g := by sorry
