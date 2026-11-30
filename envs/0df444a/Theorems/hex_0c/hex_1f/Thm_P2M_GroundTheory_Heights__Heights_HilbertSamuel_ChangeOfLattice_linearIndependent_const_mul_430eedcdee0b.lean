-- Prove2me | Theorems.hex_0c.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_linearIndependent_const_mul_430eedcdee0b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_linearIndependent_const_mul_430eedcdee0b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:12:51.680275+00:00
-- url     : https://prove2.me/theorems/0c1fcee8-76ac-5747-ac04-9b26daf18359
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice linear Independent const mul 430eedcdee0b: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice linear Independent
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice linear Independent const mul 430eedcdee0b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice linear Independent const mul 430eedcdee0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L193-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L193-L195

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_linearIndependent_const_mul_430eedcdee0b {c : Ω} (hc : c ≠ 0) {x : J → Ω} (hx : LinearIndependent ℤ x) :
    LinearIndependent ℤ (fun i => c * x i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«linearIndependent_const_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_linearIndependent_const_mul_430eedcdee0b
