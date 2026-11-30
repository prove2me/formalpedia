-- Prove2me | solution 1 for GlobalTheory.BK.Cycle.norm_constantCoeff_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:24:05.517996+00:00
-- url     : https://prove2.me/submissions/30c11ab5-b2c9-4ff3-a70c-6f68baf1a1c1

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
import Theorems.hex_7e.hex_9b.Thm_GlobalTheory_BK_Cycle_DomTerm_unique
import Theorems.hex_b8.hex_1b.Thm_GlobalTheory_BK_Cycle_DomTerm_mul
import Theorems.hex_1f.hex_45.Thm_GlobalTheory_BK_Cycle_DomTerm_pow
import Theorems.hex_21.hex_9a.Thm_GlobalTheory_BK_Cycle_exists_domTerm_of_lt_one
import Theorems.hex_4b.hex_c7.Thm_GlobalTheory_BK_Cycle_exists_domTerm_of_mul
import Theorems.hex_f0.hex_e3.Thm_GlobalTheory_BK_Cycle_domTerm_E_one
import Theorems.hex_ff.hex_e5.Thm_GlobalTheory_BK_Cycle_domTerm_E_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.BK.Cycle
theorem _root_.solution {l e n d : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hre : r ^ e = ‖(l : K)‖) {k k' : K⟦X⟧} (hk : ∀ m, ‖coeff m k‖ ≤ 1)
    (hk' : ∀ m, ‖coeff m k'‖ ≤ 1) (h : k * k' = E K l e ^ n) (hd : DomTerm 1 k d 1) :
    ‖constantCoeff k‖ = r ^ d := by
  have hl1 : ‖(l : K)‖ < 1 := hre ▸ pow_lt_one₀ hr.le hr1 he.ne'
  have hE1 : DomTerm 1 (E K l e ^ n) (e * n) 1 := by
    have hx := (domTerm_E_one (K := K) he hl1).pow one_pos n
    rwa [one_pow] at hx
  rw [← h] at hE1
  obtain ⟨d', hd'⟩ := exists_domTerm_of_mul (j := e * n) hk' hk (by rw [mul_comm k' k]; exact hE1)
  have hdeg : d + d' = e * n := ((hd.mul one_pos hd').unique hE1).1
  have hkd : ‖coeff d k‖ = 1 := by
    have hx := hd.2.1
    rwa [one_pow, mul_one] at hx
  have hkd' : ‖coeff d' k'‖ = 1 := by
    have hx := hd'.2.1
    rwa [one_pow, mul_one] at hx
  obtain ⟨i, c, hic⟩ := exists_domTerm_of_lt_one hr hr1 hk (m := d)
    (fun h0 => by rw [h0, norm_zero] at hkd; exact zero_ne_one hkd)
  obtain ⟨i', c', hic'⟩ := exists_domTerm_of_lt_one hr hr1 hk' (m := d')
    (fun h0 => by rw [h0, norm_zero] at hkd'; exact zero_ne_one hkd')
  have hEr : DomTerm r (E K l e ^ n) (0 * n) ((r ^ e) ^ n) := (domTerm_E_root he hr hre).pow hr n
  rw [← h] at hEr
  obtain ⟨hsum, hcc⟩ := (hic.mul hr hic').unique hEr
  have hi0 : i = 0 := by omega
  subst hi0
  have hc : ‖constantCoeff k‖ = c := by
    have hx := hic.2.1
    rwa [pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply] at hx
  rw [hc]
  have hcd : r ^ d ≤ c := by
    have hx := hic.2.2.1 d
    rwa [hkd, one_mul] at hx
  have hcd' : r ^ d' ≤ c' := by
    have hx := hic'.2.2.1 d'
    rwa [hkd', one_mul] at hx
  have hprod : (r ^ e) ^ n = r ^ d * r ^ d' := by rw [← pow_mul, ← pow_add, hdeg]
  by_contra hne
  have hlt : r ^ d < c := lt_of_le_of_ne hcd (Ne.symm hne)
  have hx : r ^ d * r ^ d' < c * c' := mul_lt_mul hlt hcd' (pow_pos hr d') hic.1.le
  linarith
end GlobalTheory.BK.Cycle
