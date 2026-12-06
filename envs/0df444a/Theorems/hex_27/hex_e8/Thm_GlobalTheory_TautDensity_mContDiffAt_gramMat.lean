-- Prove2me | Theorems.hex_27.hex_e8.Thm_GlobalTheory_TautDensity_mContDiffAt_gramMat
-- name    : GlobalTheory.TautDensity.mContDiffAt_gramMat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:10:26.562487+00:00
-- url     : https://prove2.me/theorems/27e8d7f1-eb9b-5101-b751-46462fb9a8ae
-- title:
--   Taut Density: m Cont Diff At gram Mat
-- statement:
--   The Taut Density construction uses the m Cont Diff At gram Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMatrixGreenValue.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMatrixGreenValue.lean#L62-L65

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_83.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.TautDensity

theorem GlobalTheory.TautDensity.mContDiffAt_gramMat (z : ReciprocityTheory.L2DbarEstimates.V 1) : MContDiffAt 1 gramMat z := by sorry
