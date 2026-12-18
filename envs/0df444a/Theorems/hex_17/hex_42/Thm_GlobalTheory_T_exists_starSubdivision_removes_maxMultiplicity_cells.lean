-- Prove2me | Theorems.hex_17.hex_42.Thm_GlobalTheory_T_exists_starSubdivision_removes_maxMultiplicity_cells
-- name    : GlobalTheory.T.exists_starSubdivision_removes_maxMultiplicity_cells
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:14:37.478784+00:00
-- url     : https://prove2.me/theorems/17420a84-45b1-571e-9837-f1f6c5da6584
-- title:
--   T: exists star Subdivision removes max Multiplicity cells
-- statement:
--   The T construction uses the exists star Subdivision removes max Multiplicity cells property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStarSubdivisionRemovesMaxMultiplicityCellsStatement.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStarSubdivisionRemovesMaxMultiplicityCellsStatement.lean#L7-L13

import Mathlib
import Definitions.hex_0d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionRemovesMaxMultiplicityCells
import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_ac.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionRemovesMaxMultiplicityCellsStatement
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_starSubdivision_removes_maxMultiplicity_cells : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (φ lab : InvFun (𝓞 E)),
    (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Dominates H.bar X) →
    IsPolyFan H.bar q φ → IsTwInv H φ → IsTwInv H lab → SimpLab H.bar q φ lab → ∀ M n : ℕ, 2 ≤ M →
    maxMult H.bar q φ ≤ M → MultCellsAmong H.bar q φ M (n + 1) →
    ∃ φ' lab' : InvFun (𝓞 E), IsPolyFan H.bar q φ' ∧ IsTwInv H φ' ∧ IsTwInv H lab' ∧ SimpLab H.bar q φ' lab' ∧
      Subordinate H.bar q φ' φ ∧ maxMult H.bar q φ' ≤ M ∧ MultCellsAmong H.bar q φ' M n := by sorry
