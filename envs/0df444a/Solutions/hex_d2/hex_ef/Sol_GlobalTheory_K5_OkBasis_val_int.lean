-- Prove2me | solution 1 for GlobalTheory.K5.OkBasis.val_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:51:44.330071+00:00
-- url     : https://prove2.me/submissions/815681c4-7b69-4105-aae8-378b8bbc8fd5

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OkBasis
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
namespace GlobalTheory.K5.OkBasis
theorem _root_.solution (φ : ℤ_[p] →+* L) (hφ : ∀ z, v (φ z) ≤ 1) {z : ℤ_[p]} (hz : z ≠ 0) :
    ∃ n : ℕ, v (φ z) = v (p : L) ^ n := by
  refine ⟨z.valuation, ?_⟩
  set u := PadicInt.unitCoeff hz
  have hu : v (φ u) = 1 := by
    refine le_antisymm (hφ _) ?_
    have h1 : v (φ u) * v (φ (u⁻¹ : ℤ_[p]ˣ)) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    calc (1 : ℝ≥0) = v (φ u) * v (φ (u⁻¹ : ℤ_[p]ˣ)) := h1.symm
      _ ≤ v (φ u) := mul_le_of_le_one_right' (hφ _)
  conv_lhs => rw [PadicInt.unitCoeff_spec hz]
  rw [map_mul, map_mul, hu, one_mul, map_pow, map_pow, map_natCast]
end GlobalTheory.K5.OkBasis
