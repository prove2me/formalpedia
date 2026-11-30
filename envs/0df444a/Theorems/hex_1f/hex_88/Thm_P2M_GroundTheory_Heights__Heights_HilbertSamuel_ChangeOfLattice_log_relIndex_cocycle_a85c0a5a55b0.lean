-- Prove2me | Theorems.hex_1f.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_log_relIndex_cocycle_a85c0a5a55b0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_log_relIndex_cocycle_a85c0a5a55b0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:12:51.669785+00:00
-- url     : https://prove2.me/theorems/1f881e24-a607-578b-858a-acde4437e0ae
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice log rel Index cocycle a85c0a5a55b0: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice log rel Index cocycle a85c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice log rel Index cocycle a85c0a5a55b0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice log rel Index cocycle a85c0a5a55b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L153-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L153-L168

import Mathlib
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_log_relIndex_cocycle_a85c0a5a55b0 {M L L' : AddSubgroup Ω} (hL : M ≤ L) (hL' : M ≤ L')
    (h1 : M.relIndex L ≠ 0) (h2 : M.relIndex L' ≠ 0) :
    Real.log (L.relIndex L') - Real.log (L'.relIndex L) =
      Real.log (M.relIndex L') - Real.log (M.relIndex L) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«log_relIndex_cocycle» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_log_relIndex_cocycle_a85c0a5a55b0
