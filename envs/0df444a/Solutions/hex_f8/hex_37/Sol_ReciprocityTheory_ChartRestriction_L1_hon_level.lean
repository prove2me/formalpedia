-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.hon_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:34:58.536468+00:00
-- url     : https://prove2.me/submissions/b21f6a0e-3d73-4cc2-b673-d4a895be5adc

import Mathlib
import Definitions.hex_2e.hex_3f.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_DivByPartialYAtZeroSubstAtXAtY
import Definitions.hex_99.hex_a7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgHonD
import Definitions.hex_b0.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_SubstOfLog
import Theorems.hex_9c.hex_eb.Thm_ReciprocityTheory_ChartRestriction_L1_hon_shape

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
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] {l : ℕ} {σ : K →+* K}
variable {lam : PowerSeries K} {Φ : MvPowerSeries (Fin 2) K} {A : PowerSeries K} {a : K}
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (hF : FrobField K l σ) (h : HD σ lam Φ A a) {e : PowerSeries K}
    (he0 : constantCoeff e = 0) (he : IntegralPS e) (hlog : lam.subst e = C (l : K) * lam)
    (hlev : ∃ i, i ≤ l ^ 2 ∧ ‖coeff i e‖ = 1) : ‖coeff (l ^ 2) e‖ = 1 := by
  obtain ⟨hh, -, hc, -⟩ := hon_shape hF h he0 he hlog
  obtain ⟨i, hi, hi1⟩ := hlev
  have hq0 : l ^ 2 ≠ 0 := pow_ne_zero _ hF.prime.ne_zero
  by_cases hdvd : l ^ 2 ∣ i
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [coeff_zero_eq_constantCoeff_apply, he0, norm_zero] at hi1
      exact absurd hi1 zero_ne_one
    · rw [← le_antisymm hi (Nat.le_of_dvd hpos hdvd)]
      exact hi1
  · have h1 := hc i
    rw [map_sub, coeff_subst_X_pow hq0, if_neg hdvd, sub_zero, hi1] at h1
    exact absurd h1 (not_le.2 hF.norm_l)
end ReciprocityTheory.ChartRestriction.L1
