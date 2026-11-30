-- Prove2me | Theorems.hex_48.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionL2Lattice_finite_chartLat_b4c5a8e66d4f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionL2Lattice_finite_chartLat_b4c5a8e66d4f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:25:10.391241+00:00
-- url     : https://prove2.me/theorems/485df7d9-a2f8-550f-9e37-86ef3d6e130d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section L2 Lattice finite chart Lat b4c5a8e66d4f: P2 M Ground Theory Heights  Heights Hilbert Samuel Section L2 Lattice finite chart Lat b4c5a8e66d4f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section L2 Lattice finite chart Lat b4c5a8e66d4f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section L2 Lattice finite chart Lat b4c5a8e66d4f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsMultiHomogSumSmulMap.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsMultiHomogSumSmulMap.lean#L49-L56

import Mathlib
import Definitions.hex_27.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsBoundedAtOfIsBoundedH
import Definitions.hex_45.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRankBound
import Definitions.hex_b2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionSupBound
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_7e.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealFormsOnPoints
import Definitions.hex_7d.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntConst
import Definitions.hex_a3.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsMultiHomogSumSmulMap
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionL2Lattice
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionL2Lattice_finite_chartLat_b4c5a8e66d4f (y : (Σ k, ι k) → Ω) (a : K → ℤ) (τ : ℕ) (hfin : Module.Finite ℤ (chartLatNm y a τ)) :
    Module.Finite ℤ (chartLat y a τ) ∧
      Module.finrank ℤ (chartLat y a τ) ≤ Module.finrank ℤ (chartLatNm y a τ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionL2Lattice».«finite_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionL2Lattice_finite_chartLat_b4c5a8e66d4f
