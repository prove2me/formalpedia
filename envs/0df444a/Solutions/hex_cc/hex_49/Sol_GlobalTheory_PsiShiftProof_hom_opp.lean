-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.hom_opp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:36:34.992515+00:00
-- url     : https://prove2.me/submissions/5c00927b-4657-4a13-a7ab-2888e704197f

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_88.hex_f5.Thm_GlobalTheory_PsiShiftProof_opp_add
import Theorems.hex_d0.hex_99.Thm_GlobalTheory_PsiShiftProof_opp_nat
import Theorems.hex_4c.hex_02.Thm_GlobalTheory_PsiShiftProof_opp_mul
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_PsiShiftProof_opp_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (σ : k⟦X⟧ →+* k⟦X⟧) (m : ℕ) (h : σ (1 + PowerSeries.X) = (1 + PowerSeries.X) ^ m) (z : ℤ_[l]) :
    σ (onePlusPow k l z) = onePlusPow k l z ^ m := by
  haveI : CharP k⟦X⟧ l := charP_of_injective_algebraMap (algebraMap k k⟦X⟧).injective l
  have hX : PowerSeries.X ∣ σ PowerSeries.X := by
    rw [map_add, map_one, ← eq_sub_iff_add_eq'] at h
    rw [h, PowerSeries.X_dvd_iff]; simp
  have key : ∀ N : ℕ, PowerSeries.X ^ N ∣ σ (onePlusPow k l z) - onePlusPow k l z ^ m := by
    intro N
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec N z)
    have hz : z = (z.appr N : ℕ) + ((l ^ N : ℕ) : ℤ_[l]) * w := by push_cast; linear_combination hw
    have h1 : PowerSeries.X ∣ σ (onePlusPow k l w) - onePlusPow k l w ^ m := by
      obtain ⟨c, hc⟩ := opp_dvd (k := k) w
      have h2 : PowerSeries.X ∣ σ (onePlusPow k l w) - 1 := by
        rw [← map_one σ, ← map_sub, hc, map_mul]; exact hX.mul_right _
      have h3 : PowerSeries.X ∣ onePlusPow k l w ^ m - 1 :=
        (opp_dvd w).trans (by simpa using sub_dvd_pow_sub_pow (onePlusPow k l w) 1 m)
      simpa using dvd_sub h2 h3
    rw [hz, opp_add, opp_nat, opp_mul, map_mul, map_pow, map_pow, h, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm m, ← mul_sub, mul_comm (l ^ N) m, pow_mul (onePlusPow k l w), ← sub_pow_char_pow]
    exact ((pow_dvd_pow _ (Nat.lt_pow_self hl.out.one_lt).le).trans (pow_dvd_pow_of_dvd h1 _)).mul_left _
  rw [← sub_eq_zero]
  ext n
  exact PowerSeries.X_pow_dvd_iff.1 (key (n + 1)) n (by omega)
end GlobalTheory.PsiShiftProof
