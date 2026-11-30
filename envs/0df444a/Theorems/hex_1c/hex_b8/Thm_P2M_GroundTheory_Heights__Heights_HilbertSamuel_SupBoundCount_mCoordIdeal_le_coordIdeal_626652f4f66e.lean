-- Prove2me | Theorems.hex_1c.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_mCoordIdeal_le_coordIdeal_626652f4f66e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_mCoordIdeal_le_coordIdeal_626652f4f66e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:25:01.376173+00:00
-- url     : https://prove2.me/theorems/1cb83019-5239-58ef-aa21-8e1d5b0faa84
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count m Coord Ideal le coord Ideal 626652f4f66e: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count m Coord Ideal le coord
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count m Coord Ideal le coord Ideal 626652f4f66e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count m Coord Ideal le coord Ideal 626652f4f66e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L21-L31

import Mathlib
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Definitions.hex_46.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMinkowskiCount
import Definitions.hex_3c.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_CovolumeGram
import Definitions.hex_d3.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStB
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_mCoordIdeal_le_coordIdeal_626652f4f66e (y : (Σ k, ι k) → Ω) : mCoordIdeal y ≤ coordIdeal ℤ y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«mCoordIdeal_le_coordIdeal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_mCoordIdeal_le_coordIdeal_626652f4f66e
