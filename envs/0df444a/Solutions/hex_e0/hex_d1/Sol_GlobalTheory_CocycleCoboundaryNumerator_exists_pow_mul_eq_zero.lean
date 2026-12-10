-- Prove2me | solution 1 for GlobalTheory.CocycleCoboundaryNumerator.exists_pow_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T10:18:55.104737+00:00
-- url     : https://prove2.me/submissions/46ed3dfe-51c3-416b-98ae-53e80c6bcfea

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_b0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulEqZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CocycleCoboundaryNumerator
namespace GlobalTheory.CocycleCoboundaryNumerator
theorem _root_.solution (R : Type) [CommRing R] (D : Type) [CommRing D] [Algebra R D]
    (u x : D)
    (h : ∀ (E : Type) [CommRing E] [Algebra R E] (ψ : D →ₐ[R] E), IsUnit (ψ u) → ψ x = 0) :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → u ^ M * x = 0 := by
  let L := Localization.Away u
  have h0 : algebraMap D L x = 0 :=
    h L (IsScalarTower.toAlgHom R D L) (IsLocalization.Away.algebraMap_isUnit u)
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers u) L x).mp h0
  refine ⟨m, fun M hM => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hM
  have hm' : u ^ m * x = 0 := hm
  rw [pow_add, mul_comm (u ^ m), mul_assoc, hm', mul_zero]
end GlobalTheory.CocycleCoboundaryNumerator
