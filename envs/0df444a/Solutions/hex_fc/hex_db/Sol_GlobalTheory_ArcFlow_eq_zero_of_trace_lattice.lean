-- Prove2me | solution 1 for GlobalTheory.ArcFlow.eq_zero_of_trace_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:25:30.988382+00:00
-- url     : https://prove2.me/submissions/41b9eb98-e8c0-47cb-8ede-df7cabb5c558

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfTraceLattice
import Theorems.hex_80.hex_14.Thm_GlobalTheory_ArcFlow_eq_zero_of_herm_lattice
import Theorems.hex_ea.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_eq_zero_of_trace
import Theorems.hex_27.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_right
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing GlobalTheory.ArcQ
open GlobalTheory GlobalTheory.ArcFlow
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r : ℕ} (X : Data E r)
namespace GlobalTheory.ArcFlow
theorem _root_.solution (w : Fin r → E)
    (h : ∀ v ∈ X.Λ, Algebra.trace ℚ E (X.ξ0 * herm X.Gm w v) = 0) : w = 0 := by
  refine eq_zero_of_herm_lattice X w fun v hv => ?_
  have := eq_zero_of_trace (X.ξ0 * herm X.Gm w v) fun β => by
    have h1 := h _ (X.Λ.smul_mem β hv)
    rw [show β • v = (β : E) • v from rfl, herm_smul_right] at h1
    rw [← h1]; congr 1; ring
  exact (mul_eq_zero.1 this).resolve_left X.ξ0_ne
end GlobalTheory.ArcFlow
