-- Prove2me | Theorems.hex_1f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_secM_fg_90a5475139ae
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_secM_fg_90a5475139ae
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:18:09.004739+00:00
-- url     : https://prove2.me/theorems/1fd27522-0d74-43bd-95f3-8162829287dc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite sec M fg 90a5475139ae: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite sec M fg 90a5475139ae
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite sec M fg 90a5475139ae construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite sec M fg 90a5475139ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L101-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L101-L128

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_secM_fg_90a5475139ae (y : (Σ k, ι k) → Ω) (d : K → ℕ) : (secM y d).FG := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionLatticeFinite».«secM_fg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_secM_fg_90a5475139ae
