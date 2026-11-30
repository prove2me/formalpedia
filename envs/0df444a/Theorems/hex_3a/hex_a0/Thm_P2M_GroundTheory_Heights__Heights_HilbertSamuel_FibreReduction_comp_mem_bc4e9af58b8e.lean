-- Prove2me | Theorems.hex_3a.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_comp_mem_bc4e9af58b8e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_comp_mem_bc4e9af58b8e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:19:24.827657+00:00
-- url     : https://prove2.me/theorems/3aa08e38-087b-55fd-ac3e-16a329da9898
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction comp mem bc4e9af58b8e: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction comp mem bc4e9af58b8e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction comp mem bc4e9af58b8e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction comp mem bc4e9af58b8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L45-L52

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {R : Type} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_comp_mem_bc4e9af58b8e {P : Ideal (MRingOver R ι)} (hP : IsMultiHomogIdeal P) {q : MRingOver R ι} (hq : q ∈ P)
    (D : K → ℕ) : weightedHomogeneousComponent blockWt D q ∈ P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«comp_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_comp_mem_bc4e9af58b8e
