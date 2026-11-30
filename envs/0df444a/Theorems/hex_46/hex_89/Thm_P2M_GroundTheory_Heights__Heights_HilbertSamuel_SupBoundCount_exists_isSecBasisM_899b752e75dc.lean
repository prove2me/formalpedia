-- Prove2me | Theorems.hex_46.hex_89.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_exists_isSecBasisM_899b752e75dc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_exists_isSecBasisM_899b752e75dc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:44:49.697669+00:00
-- url     : https://prove2.me/theorems/46895fe5-36f0-59f9-9b38-0d8baa789d56
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count exists is Sec Basis M 899b752e75dc: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count exists is Sec Basis M 899b752e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count exists is Sec Basis M 899b752e75dc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count exists is Sec Basis M 899b752e75dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L425-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L425-L465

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
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_exists_isSecBasisM_899b752e75dc (y : (Σ k, ι k) → Ω) (k₀ : K) (n : ℕ) :
    ∃ p : (Σ r : ℕ, Fin r → MvPolynomial (Σ k, ι k) ℚ), IsSecBasisM y k₀ n p.2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«exists_isSecBasisM» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_exists_isSecBasisM_899b752e75dc
