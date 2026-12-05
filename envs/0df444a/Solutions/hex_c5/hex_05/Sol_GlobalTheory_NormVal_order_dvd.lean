-- Prove2me | solution 1 for GlobalTheory.NormVal.order_dvd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:21:04.321624+00:00
-- url     : https://prove2.me/submissions/7525a0c5-b791-48cc-8225-ecac0508db19

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_38.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariantStatement
import Definitions.hex_d9.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresentaStatement
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizesStatement
import Definitions.hex_33.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBoundStatement
import Definitions.hex_b1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairNormPadicValuationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormVal
variable {p : ℕ} [Fact p.Prime]
theorem solution {f r N : ℕ} (h : r ≤ 2 * N) :
    8 ^ (2 * f * r) * (2 * (2 * f * r)).factorial ∣ 8 ^ (4 * f * N) * (8 * f * N).factorial := by
  have h1 : 2 * f * r ≤ 4 * f * N := by
    calc 2 * f * r ≤ 2 * f * (2 * N) := Nat.mul_le_mul_left _ h
      _ = 4 * f * N := by ring
  have h2 : 2 * (2 * f * r) ≤ 8 * f * N := by
    calc 2 * (2 * f * r) ≤ 2 * (4 * f * N) := Nat.mul_le_mul_left 2 h1
      _ = 8 * f * N := by ring
  exact mul_dvd_mul (pow_dvd_pow 8 h1) (Nat.factorial_dvd_factorial h2)
