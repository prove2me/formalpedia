-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallPt.norm_coeff_one_cub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:58:16.424412+00:00
-- url     : https://prove2.me/submissions/fa555878-e630-4ac8-991b-2fc9fc4863c2

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_17.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]
variable {M : Mdl q}
namespace GlobalTheory.MomOne.SmallPt
theorem _root_.solution (h : M.Ok) {u : ℂ_[q]} (hu : ‖u‖ < 1) : ‖coeff 1 (cub M.W u)‖ = 1 := by
  unfold Mdl.Ok at h
  obtain ⟨-, h1, h2, -, -, -, -, -, -⟩ := h
  have hs : ‖M.W.a₁ * u + M.W.a₂ * u ^ 2‖ < 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt hu
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) h2).trans_lt
        (pow_lt_one₀ (norm_nonneg _) hu two_ne_zero)
  rw [cub, coeff_mk, if_pos rfl]
  have hne : ‖(1 : ℂ_[q])‖ ≠ ‖-(M.W.a₁ * u + M.W.a₂ * u ^ 2)‖ := by
    rw [norm_one, norm_neg]; exact hs.ne'
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one, norm_neg,
    max_eq_left hs.le]
end GlobalTheory.MomOne.SmallPt
