-- Prove2me | Theorems.hex_25.hex_fd.Thm_LateralTheory_E_LevelsPf_int_of_gen
-- name    : LateralTheory.E.LevelsPf.int_of_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:07:38.061143+00:00
-- url     : https://prove2.me/theorems/25fdb841-38bf-55de-97a9-c9f9b2959dd7
-- title:
--   Levels Pf: int of gen
-- statement:
--   The Levels Pf construction uses the int of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevelsGeneration/LevelsOfGen.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevelsGeneration/LevelsOfGen.lean#L9-L24

import Definitions.hex_8a.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_CechLevels_CechLevelsOf
import Definitions.hex_15.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration_LevelsOfGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LevelsPf
open LateralTheory.E.CechLevelsPf

theorem LateralTheory.E.LevelsPf.int_of_gen {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] (φ : A →+* A') (hφ : φ.IsIntegral)
    (χ : A →+* B) {ι : Type} (l : ι → (A' →+* B)) (hl : ∀ i, (l i).comp φ = χ)
    (hc : Subring.closure (⋃ i, Set.range (l i)) = ⊤) : χ.IsIntegral := by sorry
