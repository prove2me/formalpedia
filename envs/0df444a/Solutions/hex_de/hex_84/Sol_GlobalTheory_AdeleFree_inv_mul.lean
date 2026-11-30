-- Prove2me | solution 1 for GlobalTheory.AdeleFree.inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:34:52.30468+00:00
-- url     : https://prove2.me/submissions/f2cb296b-87e2-4dbe-812d-eeee31b46e8a

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_c6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSumIntegralBasis
import Definitions.hex_f0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CoordDivisible
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AdelicPairReducedBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.AdeleFree
variable {A : Type} [CommRing A]
namespace GlobalTheory.AdeleFree
theorem _root_.solution (φ : ℚ →+* A) {N : ℕ} (hN : 0 < N) : φ (N : ℚ)⁻¹ * (N : A) = 1 := by
  rw [← map_natCast φ N, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), map_one]
end GlobalTheory.AdeleFree
