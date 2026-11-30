-- Prove2me | Theorems.hex_05.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_prod_inv_ne_zero_1d7ec24f9606
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_prod_inv_ne_zero_1d7ec24f9606
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:25:43.960532+00:00
-- url     : https://prove2.me/theorems/05d59071-39b8-554c-974d-c79553f87e01
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite prod inv ne zero 1d7ec24f9606: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite prod inv ne zero 1d7e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite prod inv ne zero 1d7ec24f9606 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite prod inv ne zero 1d7ec24f9606 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L222-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L222-L223

import Mathlib
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionLatticeFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (c0 : ∀ k, ι k) (hc0 : ∀ k, y ⟨k, c0 k⟩ ≠ 0)
omit [∀ k, Fintype (ι k)]
include hc0

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_prod_inv_ne_zero_1d7ec24f9606 (d : K → ℕ) : (∏ k, (y ⟨k, c0 k⟩)⁻¹ ^ d k) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionLatticeFinite».«prod_inv_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_prod_inv_ne_zero_1d7ec24f9606
