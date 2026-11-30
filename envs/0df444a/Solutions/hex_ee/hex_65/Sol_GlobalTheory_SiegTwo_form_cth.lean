-- Prove2me | solution 1 for GlobalTheory.SiegTwo.form_cth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:13:31.85313+00:00
-- url     : https://prove2.me/submissions/2a5c01f0-6edf-47d9-a02c-1f2badd8f9f9

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
import Theorems.hex_4b.hex_67.Thm_GlobalTheory_SiegTwo_IsU_mul
import Theorems.hex_5e.hex_20.Thm_GlobalTheory_SiegTwo_IsU_inv
import Theorems.hex_a4.hex_d0.Thm_GlobalTheory_SiegTwo_Form_congr
import Theorems.hex_72.hex_17.Thm_GlobalTheory_SiegTwo_Form_mono
import Theorems.hex_ea.hex_b6.Thm_GlobalTheory_SiegTwo_Form_ne
import Theorems.hex_02.hex_07.Thm_GlobalTheory_SiegTwo_Form_mul
import Theorems.hex_92.hex_40.Thm_GlobalTheory_SiegTwo_Form_inv
import Theorems.hex_c4.hex_38.Thm_GlobalTheory_SiegTwo_Form_pow
import Theorems.hex_63.hex_0f.Thm_GlobalTheory_SiegTwo_form_Th
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_ac.hex_09.Thm_GlobalTheory_SiegQ_Good_inv
import Theorems.hex_9a.hex_eb.Thm_GlobalTheory_SiegQ_Good_pow
import Theorems.hex_7c.hex_a8.Thm_GlobalTheory_Sieg_DlogOne_LD_inv
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_Sieg_DlogOne_LD_mul
import Theorems.hex_d2.hex_65.Thm_GlobalTheory_Sieg_DlogOne_LD_pow
import Theorems.hex_1f.hex_db.Thm_GlobalTheory_Sieg_DlogOne_tprod_cthFac_eq
import Theorems.hex_17.hex_f3.Thm_GlobalTheory_Sieg_Gal_Cj_congr
import Theorems.hex_bf.hex_9d.Thm_GlobalTheory_Sieg_Gal_Cj_mul
import Theorems.hex_00.hex_fe.Thm_GlobalTheory_Sieg_Gal_Rel_congr
import Theorems.hex_d0.hex_5e.Thm_GlobalTheory_Sieg_Gal_Rel_inv
import Theorems.hex_46.hex_06.Thm_GlobalTheory_Sieg_Gal_Rel_mul
import Theorems.hex_3d.hex_ef.Thm_GlobalTheory_Sieg_Gal_Rel_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model Filter
open GlobalTheory GlobalTheory.SiegTwo
variable {M : ℕ} {A : ℤ} {v : ℂ}
namespace GlobalTheory.SiegTwo
theorem _root_.solution (hM : 0 < M) (hv : ‖v‖ = 1) {c : ℕ} (h1 : ¬ (M : ℤ) ∣ A) (h2 : ¬ (M : ℤ) ∣ A * c) :
    Form M A v (fun z => cth c (z ^ M) (z ^ A * v))
      (fun z => (kk c : ℂ) + c ^ 2 * E (z ^ M) (z ^ A * v) - c * E (z ^ M) ((z ^ A * v) ^ c)) := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have a := form_Th (A := A) hM hv (j := 1) h1 (by simp)
  have b := form_Th (A := A) hM hv (j := c) h2 (by simp)
  have m := Form.mono (M := M) (A := A) (v := v) (σ := (-1) ^ kk c)
    (k := (M * ((c ^ 2 - 1) / 12) : ℕ) + A * kk c) (i := kk c)
    (by rcases Int.even_or_odd (kk c) with h | h
        · exact Or.inl h.neg_one_zpow
        · exact Or.inr h.neg_one_zpow) (by simp)
  refine ((m.mul hv0 (a.pow hv0 (c ^ 2))).mul hv0 (b.inv hv0)).congr fun z hz0 hz => ?_
  have hq : ‖z ^ M‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hM.ne'
  have e : z ^ (A * c) * v ^ (c : ℤ) = (z ^ A * v) ^ c := by rw [zpow_mul, zpow_natCast, zpow_natCast, mul_pow]
  have hb := b.ne hv0 hz0 hz
  simp only [e, Th, mul_assoc] at hb
  simp only [e, zpow_one]
  constructor
  · rw [cth, tprod_cthFac_eq hq c (right_ne_zero_of_mul hb), ← kk, zpow_add₀ hz0, zpow_natCast, pow_mul, zpow_mul,
      neg_eq_neg_one_mul (z ^ A * v), mul_zpow, mul_zpow, Th, Th]
    simp only [div_eq_mul_inv, mul_inv, mul_pow]
    ring
  · push_cast; ring
end GlobalTheory.SiegTwo
