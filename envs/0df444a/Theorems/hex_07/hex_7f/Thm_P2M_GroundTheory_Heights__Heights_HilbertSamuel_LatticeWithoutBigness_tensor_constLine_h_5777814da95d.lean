-- Prove2me | Theorems.hex_07.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_tensor_constLine_h_5777814da95d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_tensor_constLine_h_5777814da95d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:17:28.932346+00:00
-- url     : https://prove2.me/theorems/077f67a3-92a5-46ea-8a09-c1d9ab60b280
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lattice Without Bigness tensor const Line h 5777814da95d: P2 M Ground Theory Heights  Heights Hilbert Samuel Lattice Without Bigness tensor const Lin
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lattice Without Bigness tensor const Line h 5777814da95d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lattice Without Bigness tensor const Line h 5777814da95d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsSmallOfArVolPPos.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsSmallOfArVolPPos.lean#L32-L33

import Mathlib
import Definitions.hex_9f.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopConstantTwist
import Definitions.hex_5d.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalModelExists
import Definitions.hex_6a.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionPointHeight
import Definitions.hex_18.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCurvePointsFinite
import Definitions.hex_15.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveComplexPoint
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
import Definitions.hex_08.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PPtsIntegralZeroLowerNE
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_eb.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsSmallOfArVolPPos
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.LatticeWithoutBigness
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_tensor_constLine_h_5777814da95d (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (c : ℝ) (z : (Σ k, ι k) → ℂ) :
    (A.tensor (constLine c)).h z = A.h z * Real.exp (-c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LatticeWithoutBigness».«tensor_constLine_h» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_tensor_constLine_h_5777814da95d
