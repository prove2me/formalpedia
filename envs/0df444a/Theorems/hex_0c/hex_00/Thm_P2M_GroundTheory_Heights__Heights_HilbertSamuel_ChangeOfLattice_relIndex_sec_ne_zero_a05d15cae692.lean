-- Prove2me | Theorems.hex_0c.hex_00.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_relIndex_sec_ne_zero_a05d15cae692
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_relIndex_sec_ne_zero_a05d15cae692
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:18:33.239147+00:00
-- url     : https://prove2.me/theorems/0c00ca01-ba94-577c-b661-da7886b223e9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice rel Index sec ne zero a05d15cae692: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice rel Index sec ne zero a05d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice rel Index sec ne zero a05d15cae692 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice rel Index sec ne zero a05d15cae692 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L142-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L142-L151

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_relIndex_sec_ne_zero_a05d15cae692 {y z : J → Ω} {N : ℤ} (hN : N ≠ 0)
    (h : ∀ i, N • y i ∈ Submodule.span ℤ (Set.range z)) (n : ℕ) :
    (sec ℤ z n).toAddSubgroup.relIndex (sec ℤ y n).toAddSubgroup ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«relIndex_sec_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_relIndex_sec_ne_zero_a05d15cae692
