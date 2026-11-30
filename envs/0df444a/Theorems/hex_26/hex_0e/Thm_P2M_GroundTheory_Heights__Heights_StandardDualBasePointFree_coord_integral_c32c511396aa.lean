-- Prove2me | Theorems.hex_26.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_StandardDualBasePointFree_coord_integral_c32c511396aa
-- name    : P2M_GroundTheory_Heights__Heights_StandardDualBasePointFree_coord_integral_c32c511396aa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:54:32.076626+00:00
-- url     : https://prove2.me/theorems/260e9299-8af9-4eea-8fc0-8bf5e5ea50d1
-- title:
--   P2 M Ground Theory Heights  Heights Standard Dual Base Point Free coord integral c32c511396aa: P2 M Ground Theory Heights  Heights Standard Dual Base Point Free coord integral c32c511396aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Standard Dual Base Point Free coord integral c32c511396aa construction uses the P2 M Ground Theory Heights  Heights Standard Dual Base Point Free coord integral c32c511396aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStdBasePtFree.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStdBasePtFree.lean#L20-L23

import Mathlib
import Definitions.hex_89.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_SingleMemDualLatticeStandard
import Definitions.hex_5d.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualPtsOnPlane
import Definitions.hex_17.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStdBasePtFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StandardDualBasePointFree
open DualPointsOnPlane
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
omit [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StandardDualBasePointFree_coord_integral_c32c511396aa (b : Module.Basis T ℤ (dualLattice (HermLattice.standard K i))) (c : T) (j : Fin i) :
    ∃ α : 𝓞 K, (α : K) = (b c : Fin i → K) j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StandardDualBasePointFree».«coord_integral» := P2M_GroundTheory_Heights__Heights_StandardDualBasePointFree_coord_integral_c32c511396aa
