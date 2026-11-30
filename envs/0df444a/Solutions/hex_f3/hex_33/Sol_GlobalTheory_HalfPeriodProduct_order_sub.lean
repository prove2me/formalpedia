-- Prove2me | solution 1 for GlobalTheory.HalfPeriodProduct.order_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:11:19.238977+00:00
-- url     : https://prove2.me/submissions/fff98b97-c464-47e1-9c97-d90fa7f3f30c

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_a2.hex_76.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_IsogenyP
import Definitions.hex_b1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProd
import Theorems.hex_cf.hex_c0.Thm_GlobalTheory_HalfPeriodProduct_order_sigma
import Theorems.hex_9b.hex_c8.Thm_GlobalTheory_HalfPeriodProduct_analyticAt_sigma
import Theorems.hex_94.hex_79.Thm_Formalism_L2_Th1_F_IsogenyPAux_eventually_notMem
import Theorems.hex_95.hex_3a.Thm_Formalism_L2_Th1_F_OnePole_eventually_notMem
import Theorems.hex_7a.hex_83.Thm_Formalism_L2_Th1_F_PDeriv_eventually_notMem
import Theorems.hex_8c.hex_4d.Thm_Formalism_L2_Th1_F_ThreeTermRelation_eventually_notMem
import Theorems.hex_38.hex_96.Thm_Formalism_L2_Th1_F_sigmaAdd
import Theorems.hex_c8.hex_af.Thm_Formalism_L2_Th1_F_sigmaZero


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
theorem _root_.solution (L : PeriodPair) {a : ℂ} (ha : a ∉ L.lattice) (z₀ : ℂ) :
    MeromorphicAt (fun z => L.weierstrassP z - L.weierstrassP a) z₀ ∧
    meromorphicOrderAt (fun z => L.weierstrassP z - L.weierstrassP a) z₀
      = ((ind L (z₀ + a) + ind L (z₀ + -a) - 2 * ind L (z₀ + 0) : ℤ) : WithTop ℤ) := by
  classical
  have hσa : wSigma L a ≠ 0 := fun h => ha ((sigmaZero L a).1 h)
  set c : ℂ := -((wSigma L a) ^ 2)⁻¹ with hc_def
  have hc : c ≠ 0 := by simp [c, hσa]
  have heq : (fun z => L.weierstrassP z - L.weierstrassP a) =ᶠ[𝓝[≠] z₀]
      ((fun _ => c) * (fun z => wSigma L (z + a)) * (fun z => wSigma L (z + -a))
        * ((fun z => wSigma L (z + 0)) ^ 2)⁻¹) := by
    filter_upwards [IsogenyPAux.eventually_notMem L 1 z₀ one_ne_zero] with z hz
    rw [one_mul] at hz
    have hσz : wSigma L z ≠ 0 := fun h => hz ((sigmaZero L z).1 h)
    have h := sigmaAdd L z a hz ha
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, add_zero, ← sub_eq_add_neg, c]
    field_simp
    linear_combination h
  have m : ∀ b, MeromorphicAt (fun z => wSigma L (z + b)) z₀ := fun b => (analyticAt_sigma L b z₀).meromorphicAt
  have hm : MeromorphicAt ((fun _ => c) * (fun z => wSigma L (z + a)) * (fun z => wSigma L (z + -a))
        * ((fun z => wSigma L (z + 0)) ^ 2)⁻¹) z₀ :=
    (((MeromorphicAt.const c z₀).mul (m a)).mul (m (-a))).mul ((m 0).pow 2).inv
  refine ⟨hm.congr heq.symm, ?_⟩
  rw [meromorphicOrderAt_congr heq, meromorphicOrderAt_mul (((MeromorphicAt.const c z₀).mul (m a)).mul (m (-a)))
    ((m 0).pow 2).inv, meromorphicOrderAt_mul ((MeromorphicAt.const c z₀).mul (m a)) (m (-a)),
    meromorphicOrderAt_mul (MeromorphicAt.const c z₀) (m a), meromorphicOrderAt_inv,
    meromorphicOrderAt_pow (m 0), meromorphicOrderAt_const, if_neg hc, order_sigma, order_sigma, order_sigma]
  rw [show ((2 : ℕ) : WithTop ℤ) * ((ind L (z₀ + 0) : ℤ) : WithTop ℤ) = ((2 * ind L (z₀ + 0) : ℤ) : WithTop ℤ) by
    norm_cast, zero_add, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, ← WithTop.coe_add]
  congr 1
end GlobalTheory.HalfPeriodProduct
