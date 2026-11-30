-- Prove2me | Theorems.hex_24.hex_2f.Thm_GlobalTheory_T_principalCongruence_prime_pow_torsionFree
-- name    : GlobalTheory.T.principalCongruence_prime_pow_torsionFree
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:33:58.733171+00:00
-- url     : https://prove2.me/theorems/242f7d2f-3b1d-466f-9e25-d9ca77d2085d
-- title:
--   T: principal Congruence prime pow torsion Free
-- statement:
--   The T construction uses the principal Congruence prime pow torsion Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalCongruencePrimePowTorsionFreeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalCongruencePrimePowTorsionFreeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruencePrimePowTorsionFree
import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_f3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruencePrimePowTorsionFreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.principalCongruence_prime_pow_torsionFree : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] (l m a : ℕ), l.Prime → ¬ IsUnit (l : R) → 2 ≤ m → ∀ (x : Matrix (Fin a) (Fin a) R) (n : ℕ), 0 < n → (1 + ((l : R) ^ m) • x) ^ n = 1 → x = 0 := by sorry
