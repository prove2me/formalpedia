-- Prove2me | Theorems.hex_13.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_mem_span_d6b9258e79bb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_mem_span_d6b9258e79bb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:06:46.43506+00:00
-- url     : https://prove2.me/theorems/13e34275-f492-5e67-9c4c-860589c890aa
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act mem span d6b9258e79bb: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act mem span d6b9258e79bb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act mem span d6b9258e79bb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act mem span d6b9258e79bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L53-L58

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_mem_span_d6b9258e79bb {A : Matrix J J ℚ} (hA : ∀ i j, ∃ k : ℤ, A i j = k) (x : J → Ω) (i : J) :
    matAct A x i ∈ Submodule.span ℤ (Set.range x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«matAct_mem_span» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_mem_span_d6b9258e79bb
