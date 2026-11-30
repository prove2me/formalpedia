-- Prove2me | Theorems.hex_3b.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_proof_aee69f51dac1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_proof_aee69f51dac1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:23:47.951745+00:00
-- url     : https://prove2.me/theorems/3bce1d96-0097-5fbb-aaf0-1ff0bd813015
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite proof aee69f51dac1: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite proof aee69f51dac1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite proof aee69f51dac1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite proof aee69f51dac1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L258-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L258-L333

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_proof_aee69f51dac1 (hC : KH.CondStatement) : SectionLatticeFinite.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionLatticeFinite».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_proof_aee69f51dac1
