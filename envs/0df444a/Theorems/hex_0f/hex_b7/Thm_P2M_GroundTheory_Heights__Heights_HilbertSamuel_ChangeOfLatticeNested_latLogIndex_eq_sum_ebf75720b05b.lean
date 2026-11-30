-- Prove2me | Theorems.hex_0f.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_latLogIndex_eq_sum_ebf75720b05b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_latLogIndex_eq_sum_ebf75720b05b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:18:33.417374+00:00
-- url     : https://prove2.me/theorems/0fb76614-c70f-59ae-a1ed-2f9654ce29b3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice Nested lat Log Index eq sum ebf75720b05b: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice Nested lat Log Index
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice Nested lat Log Index eq sum ebf75720b05b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice Nested lat Log Index eq sum ebf75720b05b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLatticeNested.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLatticeNested.lean#L42-L55

import Mathlib
import Definitions.hex_6e.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockChainSum
import Definitions.hex_87.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockTop
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_27.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_RelIndexNeZeroOfMulMem
import Definitions.hex_6c.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLatticeNested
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLatticeNested
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_latLogIndex_eq_sum_ebf75720b05b (x : Ix κ → Ω) (B : Matrix (Ix κ) (Ix κ) ℚ)
    (hle : Submodule.span ℤ (Set.range x) ≤ Submodule.span ℤ (Set.range (matAct B x))) (n : ℕ) :
    latLogIndex x (matAct B x) n = ∑ j ∈ Finset.range n, twoBlockStep x (matAct B x) (n - j - 1) j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLatticeNested».«latLogIndex_eq_sum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_latLogIndex_eq_sum_ebf75720b05b
