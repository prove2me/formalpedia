-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QDerivative.raise_pow_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:34:11.941193+00:00
-- url     : https://prove2.me/submissions/3bf6cee0-f3f8-4bd3-bffa-054f4733ce4b

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_ea.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConnectionOnDividedPowerBasis
import Theorems.hex_ca.hex_a6.Thm_GlobalTheory_CompanionTheory_QDerivative_shift_e
import Theorems.hex_c3.hex_45.Thm_GlobalTheory_CompanionTheory_QDerivative_raise_e
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


attribute [local simp] GlobalTheory.CompanionTheory.QDerivative.shift_e
attribute [local simp] GlobalTheory.CompanionTheory.QDerivative.raise_e

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QDerivative
variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
namespace GlobalTheory.CompanionTheory.QDerivative
theorem _root_.solution (e : Module.Basis ℕ B M) (n k : ℕ) :
    (raise e ^ n) (e k) = (((k + 1).ascFactorial n : ℕ) : B) • e (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, raise_e, smul_smul,
      Nat.ascFactorial_succ, ← add_assoc]
    congr 1
    push_cast
    ring
end GlobalTheory.CompanionTheory.QDerivative
