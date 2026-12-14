-- Prove2me | solution 3 for GlobalTheory.FinWeil.mem_latA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T07:10:29.004547+00:00
-- url     : https://prove2.me/submissions/fe811278-d560-41e7-9ab6-0d6d65a18e0e

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHeisTrivial
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.FinWeil
theorem solution {D : D7} {cc : Ideal (𝓞 D.host.K)} {N N' : ℕ} {ζ : XA D N N'} :
    ζ ∈ latA D cc N N' ↔ ∀ i j, ζ i j ∈ IhE D cc := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
