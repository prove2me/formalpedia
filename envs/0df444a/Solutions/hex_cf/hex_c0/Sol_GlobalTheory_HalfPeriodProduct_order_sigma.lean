-- Prove2me | solution 1 for GlobalTheory.HalfPeriodProduct.order_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:58:24.583801+00:00
-- url     : https://prove2.me/submissions/bd3c65ed-b30b-461c-b8a0-326f041f096f

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_a2.hex_76.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_IsogenyP
import Definitions.hex_b1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProd
import Theorems.hex_79.hex_dd.Thm_Formalism_L2_Th1_F_sigmaOrder


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.HalfPeriodProduct
open Formalism.L2.Th1.F
namespace GlobalTheory.HalfPeriodProduct
theorem _root_.solution (L : PeriodPair) (b z₀ : ℂ) :
    meromorphicOrderAt (fun z => wSigma L (z + b)) z₀ = ((ind L (z₀ + b) : ℤ) : WithTop ℤ) := by
  have h := sigmaOrder L 1 b z₀ one_ne_zero
  simp only [one_mul] at h
  rw [h]
  unfold ind
  split_ifs <;> simp_all
end GlobalTheory.HalfPeriodProduct
