-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.hon_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:21:12.54513+00:00
-- url     : https://prove2.me/submissions/c7829d3e-145e-404b-9524-8b7b3be54690

import Mathlib
import Definitions.hex_a9.hex_ea.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgHonF
import Definitions.hex_77.hex_f9.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgHonG
import Definitions.hex_5c.hex_16.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgHonH
import Theorems.hex_24.hex_8a.Thm_ReciprocityTheory_ChartRestriction_L1_hon_regroup
import Theorems.hex_09.hex_64.Thm_ReciprocityTheory_ChartRestriction_L1_hon_series_coeff
import Theorems.hex_d2.hex_37.Thm_ReciprocityTheory_ChartRestriction_L1_twC_zero
import Theorems.hex_63.hex_e4.Thm_ReciprocityTheory_ChartRestriction_L1_twC_one
import Theorems.hex_6c.hex_29.Thm_ReciprocityTheory_ChartRestriction_L1_twC_eq_zero
import Theorems.hex_8a.hex_51.Thm_ReciprocityTheory_ChartRestriction_L1_hon_coeff_shift
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_a3.hex_e5.Thm_ReciprocityTheory_ChartRestriction_L1_hon_series
import Theorems.hex_60.hex_11.Thm_ReciprocityTheory_ChartRestriction_L1_twisted_division


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K] {l : ℕ}
  {σ : K →+* K}
variable {lam : PowerSeries K} {Φ : MvPowerSeries (Fin 2) K} {A : PowerSeries K} {a : K}
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (hF : FrobField K l σ) (h : HD σ lam Φ A a) {e : PowerSeries K}
    (he0 : constantCoeff e = 0) (he : IntegralPS e) (hlog : lam.subst e = C (l : K) * lam)
    (hlev : ∃ i, i ≤ l ^ 2 ∧ ‖coeff i e‖ = 1) :
    ∃ c : K, ‖c‖ = 1 ∧ IntegralPS (lam - (c / (l : K)) •
      (PowerSeries.map (σ.comp σ) lam).subst ((X : PowerSeries K) ^ (l ^ 2))) := by
  have hl : 2 ≤ l := hF.prime.two_le
  have hl0 : (l : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨c, hc0, hc, hN⟩ := hon_series hF h he0 he hlog hlev
  have hτ : ∀ x, ‖(σ.comp σ) x‖ = ‖x‖ := fun x => (hF.isom _).trans (hF.isom x)
  obtain ⟨t, ht0, htn, ht⟩ := twisted_division (σ.comp σ) hτ (l : K) hF.norm_l c hc0 hc
  have E := hon_series_coeff hl (σ.comp σ) c hN
  have hlt : ‖(l : K) * t 1‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (htn 1)).trans_lt hF.norm_l
  refine ⟨c 0 - (l : K) * t 1, ?_, fun n => ?_⟩
  · rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg, hc0]; exact hlt.ne'), norm_neg, hc0]
    exact max_eq_left hlt.le
  · have key := hon_regroup (σ.comp σ) (l : K) c t (twC l (σ.comp σ) lam n) (n + 1) (by omega)
      (fun m hm => twC_eq_zero hl _ h.lam0 (by omega)) ht0 ht
    have bd : ‖(l : K) * twC l (σ.comp σ) lam n 0
        - (c 0 - (l : K) * t 1) * twC l (σ.comp σ) lam n 1‖ ≤ ‖(l : K)‖ := by
      rw [← key]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
      rw [norm_mul]
      exact (mul_le_mul (htn i) (hon_coeff_shift hl _ hτ c h.lam0 E (Nat.le_succ n) i)
        (norm_nonneg _) zero_le_one).trans (one_mul _).le
    rw [twC_zero, twC_one] at bd
    rw [map_sub, coeff_smul, coeff_subst_X_pow (pow_ne_zero _ (by omega)), smul_eq_mul]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have : coeff n lam - (c 0 - (l : K) * t 1) / (l : K) *
        (if l ^ 2 ∣ n then coeff (n / l ^ 2) (PowerSeries.map (σ.comp σ) lam) else 0)
        = ((l : K) * coeff n lam - (c 0 - (l : K) * t 1) *
          (if l ^ 2 ∣ n then (σ.comp σ) (coeff (n / l ^ 2) lam) else 0)) / (l : K) := by
      rw [coeff_map]; field_simp
    rw [this, norm_div]
    exact div_le_one_of_le₀ bd (norm_nonneg _)
end ReciprocityTheory.ChartRestriction.L1
