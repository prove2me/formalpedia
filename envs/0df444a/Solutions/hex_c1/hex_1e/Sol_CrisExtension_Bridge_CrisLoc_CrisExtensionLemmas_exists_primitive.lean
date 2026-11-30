-- Prove2me | solution 1 for CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas.exists_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:34:20.349403+00:00
-- url     : https://prove2.me/submissions/280dbdba-5d89-43d8-a1d4-e1e3b6a802fb

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrisExtension
noncomputable section
open Ideal Reformulated.AutPerF
open scoped Nat
open CrisExtension.Bridge CrisExtension.Bridge.CrisLoc CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
theorem _root_.solution (n : ℕ) : ∀ e : Tilt p R, e.untilt = 1 → Tilt.seq n e ≠ 1 →
    ∃ (e' : Tilt p R) (k : ℕ), e = e' ^ k ∧ e'.untilt = 1 ∧ Tilt.seq 1 e' ≠ 1 := by
  induction n with
  | zero => intro e he h; exact absurd (by rw [Tilt.seq_zero, he]) h
  | succ n ih =>
    intro e he h
    by_cases h1 : Tilt.seq 1 e = 1
    · obtain ⟨e', k, hk, h2, h3⟩ := ih ((frobeniusEquiv (Tilt p R) p).symm e)
        (by rw [← Tilt.seq_zero, Tilt.seq_frobeniusEquiv_symm]; exact h1)
        (by rw [Tilt.seq_frobeniusEquiv_symm]; exact h)
      exact ⟨e', k * p, by rw [pow_mul, ← hk, frobeniusEquiv_symm_pow_p], h2, h3⟩
    · exact ⟨e, 1, (pow_one e).symm, he, h1⟩
end CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
