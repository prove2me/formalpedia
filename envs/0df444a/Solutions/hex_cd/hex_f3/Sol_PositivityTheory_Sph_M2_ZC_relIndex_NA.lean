-- Prove2me | solution 1 for PositivityTheory.Sph.M2.ZC.relIndex_NA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:19:18.951563+00:00
-- url     : https://prove2.me/submissions/2ee7cef8-ffee-4130-9435-71998290110e

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_be.hex_da.Def_Development_WeilBound_ThetaLifts_SphericalLattices_IndexComapOfCover
import Theorems.hex_ca.hex_6d.Thm_PositivityTheory_Sph_M2_ZC_relIndex_two
import Theorems.hex_7c.hex_21.Thm_PositivityTheory_Sph_M2_ZC_relIndex_MA
import Theorems.hex_09.hex_4b.Thm_PositivityTheory_Sph_M2_ZC_relIndex_NA_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.ZC
open Matrix Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {ϖ : L} {c : L →+* L} {q : ℕ}
namespace PositivityTheory.Sph.M2.ZC
theorem _root_.solution (h : IsUnramInv ϖ c q) (m : ℕ) :
    (MA m (ϖ⁻¹ * ϖ⁻¹)).relIndex (NA c m) = q ^ (2 * m * m) := by
  have h1 := relIndex_NA_sq h m (ϖ⁻¹ * ϖ⁻¹) (by rw [map_mul, map_inv₀, h.2.2.1])
  rw [relIndex_MA, relIndex_two h] at h1
  apply Nat.mul_self_inj.mp
  rw [h1]
  ring
end PositivityTheory.Sph.M2.ZC
