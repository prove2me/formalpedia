-- Prove2me | Theorems.hex_39.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_mem_chartRingZ_yr_70cc2e7497f7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_mem_chartRingZ_yr_70cc2e7497f7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:25:40.711706+00:00
-- url     : https://prove2.me/theorems/397d7584-0ede-5698-a12f-3b652d219553
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite mem chart Ring Z yr 70cc2e7497f7: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite mem chart Ring Z y
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite mem chart Ring Z yr 70cc2e7497f7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Lattice Finite mem chart Ring Z yr 70cc2e7497f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L249-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean#L249-L254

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
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_mem_chartRingZ_yr_70cc2e7497f7 (c : ∀ k, ι k) {x : fnField y} (hx : (x : Ω) ∈ chartRingZ y c) :
    x ∈ chartRingZ (yr y c0 hc0) c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionLatticeFinite».«mem_chartRingZ_yr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionLatticeFinite_mem_chartRingZ_yr_70cc2e7497f7
