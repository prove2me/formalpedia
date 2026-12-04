-- Prove2me | solution 1 for GlobalTheory.Cyc.InvBasis.tendsto_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:42:51.688486+00:00
-- url     : https://prove2.me/submissions/994f6548-133d-4bed-b5c8-e3eaa06c1d0d

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.InvBasis
namespace GlobalTheory.Cyc.InvBasis
theorem _root_.solution (x : ℕ → ℝ) (h0 : ∀ n, 0 ≤ x n) (b : ℝ) (hb : 0 < b) (hx : ∀ n, x n ≤ b ^ n) (r : ℝ)
    (hr : 0 < r) (hrb : r < b⁻¹) : Filter.Tendsto (fun k : ℕ => x k * r ^ k) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun k => mul_nonneg (h0 k) (by positivity)) (fun k => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := b * r) (by positivity) ?_)
  · rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hx k) (by positivity)
  · rwa [← lt_inv_mul_iff₀ hb, mul_one]
end GlobalTheory.Cyc.InvBasis
