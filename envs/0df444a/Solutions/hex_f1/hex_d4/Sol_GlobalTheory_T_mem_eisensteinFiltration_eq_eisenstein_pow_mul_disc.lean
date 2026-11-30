-- Prove2me | solution 1 for GlobalTheory.T.mem_eisensteinFiltration_eq_eisenstein_pow_mul_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:02:57.929878+00:00
-- url     : https://prove2.me/submissions/6d2b8548-184f-4342-9d57-5636c2d29061

import Mathlib
import Definitions.hex_cf.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemEisensteinFiltrationEqEisensteinPowMulDisc
import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_6c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemEisensteinFiltrationEqEisensteinPowMulDiscStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] (j : ℕ), ∀ φ : S O K e, φ ∈ Fil O K l e j → ∃ q ∈ Rpi O K l e, (φ : K⟦X⟧) = E K l e ^ j * q := by
  first | exact @GlobalTheory.FilDiv.mem_Fil_eq_E_pow_mul | exact GlobalTheory.FilDiv.mem_Fil_eq_E_pow_mul | (intros; apply GlobalTheory.FilDiv.mem_Fil_eq_E_pow_mul <;> assumption)
end _root_.GlobalTheory.T
