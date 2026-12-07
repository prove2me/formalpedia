-- Prove2me | solution 3 for GlobalTheory.PsCo.Pcd.rM_eq_blk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:49:06.163245+00:00
-- url     : https://prove2.me/submissions/724abc15-4ee1-44a3-8e80-be42fd3b0ba0

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_21.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PBConjTranspose
import Definitions.hex_f0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StR
import Definitions.hex_65.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousDen
import Definitions.hex_67.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjDiagReNonneg
import Definitions.hex_53.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StExpDeriv
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
import Definitions.hex_9c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivScale
import Definitions.hex_f9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StConstHolds
import Mathlib
import Definitions.hex_5d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFamF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc3
open scoped ContDiff
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pcd
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) (M : Mat n) : rM ε M = ∑ x, ‖blkM ε M x‖ ^ 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
