-- Prove2me | solution 1 for GlobalTheory.K5.TraceTower.zeta_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:02:31.254483+00:00
-- url     : https://prove2.me/submissions/6278f7b4-9aa3-432b-81fd-63deaf75a99b

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TraceTower
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.TraceTower
theorem _root_.solution (T : Tower p Ω) (m k : ℕ) : T.ζ (m + k) ^ (p ^ k) = T.ζ m := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, pow_succ', pow_mul, T.ζpow, ih]
end GlobalTheory.K5.TraceTower
