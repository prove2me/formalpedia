-- Prove2me | solution 1 for GlobalTheory.TwistRenumber.sum_indic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:31:54.761085+00:00
-- url     : https://prove2.me/submissions/96af58da-89c5-429f-bed3-e128bdd58669

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupportParahoricBiTransformingDoubleCosets
import Definitions.hex_b0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedTwistSphericalFunctionReindex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.TwistRenumber
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {n : Type} [Fintype n] [DecidableEq n] (s : Finset n) : ∑ i, indic s i = (s.card : ℤ) := by
  simp [indic, Finset.sum_ite_mem]
