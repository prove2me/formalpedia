-- Prove2me | solution 1 for GlobalTheory.TwistRenumber.reGL_symm_reGL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:31:34.819494+00:00
-- url     : https://prove2.me/submissions/23405ded-c824-4ea7-b090-c2f8b9925edb

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupportParahoricBiTransformingDoubleCosets
import Definitions.hex_b0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedTwistSphericalFunctionReindex
import Theorems.hex_fc.hex_ee.Thm_GlobalTheory_ChainStepSupp_val_reGL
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
theorem solution {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    (g : GL m k) : GlobalTheory.ChainStepSupp.reGL k e.symm (GlobalTheory.ChainStepSupp.reGL k e g) = g := by
  ext i j
  simp [GlobalTheory.ChainStepSupp.val_reGL]
