-- Prove2me | solution 1 for GlobalTheory.Hk3.Smith.v_inv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:18:45.599147+00:00
-- url     : https://prove2.me/submissions/bd5aed0e-b8f4-40e4-b9c6-fa38aa129c7e

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.Smith
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.Hk3.Smith
theorem _root_.solution {ϖ : L}
    (hϖ : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) (k : ℕ) :
    Valued.v (ϖ⁻¹ ^ k) = ((Multiplicative.ofAdd (k : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  rw [map_pow, map_inv₀, hϖ, ← WithZero.coe_inv, ← WithZero.coe_pow, ← ofAdd_neg, neg_neg, ← ofAdd_nsmul,
    nsmul_eq_mul, mul_one]
end GlobalTheory.Hk3.Smith
