-- Prove2me | solution 1 for GlobalTheory.LowRow.ParWidth.le_toNat_floor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:22:02.777029+00:00
-- url     : https://prove2.me/submissions/b2c0af3c-7b04-4e3b-8706-a79ce0a3a215

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_0f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPsiOfOverK
import Definitions.hex_cb.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAdjointScalarParts
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftModelParameterDecreasingHalfIntegralWidth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
open GlobalTheory GlobalTheory.LowRow GlobalTheory.LowRow.ParWidth
namespace GlobalTheory.LowRow.ParWidth
theorem _root_.solution (x : ℚ) : x ≤ ((⌊x⌋.toNat : ℕ) : ℚ) + 1 := by
  have h1 := Int.lt_floor_add_one x
  have h2 : ((⌊x⌋ : ℤ) : ℚ) ≤ (((⌊x⌋.toNat : ℕ) : ℤ) : ℚ) := by exact_mod_cast Int.self_le_toNat _
  rw [Int.cast_natCast] at h2
  linarith
end GlobalTheory.LowRow.ParWidth
