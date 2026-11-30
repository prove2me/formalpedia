-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.twist_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:22:13.943175+00:00
-- url     : https://prove2.me/submissions/f434e4df-b402-4295-b0f2-14a033bf661d

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_a6.hex_22.Thm_GlobalTheory_PsiShiftProof_mem_Dp_zero
import Theorems.hex_ff.hex_9b.Thm_GlobalTheory_PsiShiftProof_coe_mem
import Theorems.hex_42.hex_c8.Thm_GlobalTheory_PsiShiftProof_Dp_mul
import Theorems.hex_f6.hex_c5.Thm_GlobalTheory_PsiShiftProof_gam_int
import Theorems.hex_97.hex_e3.Thm_GlobalTheory_PsiShiftProof_gam_vv
import Theorems.hex_61.hex_2e.Thm_GlobalTheory_PsiShiftProof_gam_sub_mem
import Theorems.hex_16.hex_5e.Thm_GlobalTheory_PsiShiftProof_mem_sh_piLat
import Theorems.hex_fb.hex_b5.Thm_GlobalTheory_PsiShiftProof_isLat_piLat
import Theorems.hex_5e.hex_d2.Thm_GlobalTheory_PsiShiftProof_semiOp_apply
import Theorems.hex_23.hex_4b.Thm_GlobalTheory_PsiShiftProof_semi_semiOp
import Theorems.hex_d4.hex_f2.Thm_GlobalTheory_PhiGam_TwistShift_bijOn_twist
import Theorems.hex_2e.hex_37.Thm_GlobalTheory_PhiGam_sh_zero_eq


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
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l] {n : ℕ}
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (h5 : 5 ≤ l) (H : Matrix (Fin n) (Fin n) k⸨X⸩) (hH : ∀ i m, (H - 1) i m ∈ Dp k 2)
    {j : ℕ} (h0 : 0 < j) (h1 : j < l) (s : ℤ) :
    Set.BijOn (fun y => (1 + vv k) ^ j • semiOp (gamPi k l) H y - y) (sh s (piLat k n)) (sh (s + 1) (piLat k n)) := by
  refine TwistShift.bijOn_twist (gamPi k l) _ (semi_semiOp _ H) gam_int (gam_vv h5) _ isLat_piLat ?_ j ?_ s
  · intro x hx
    rw [← sh_zero_eq (piLat k n), mem_sh_piLat] at hx
    refine mem_sh_piLat.2 fun i => ?_
    have : (semiOp (gamPi k l) H x - x) i =
        ∑ m, (H - 1) i m * gamPi k l (x m) + (gamPi k l (x i) - x i) := by
      simp [semiOp_apply, sub_mul, Matrix.one_apply]
    rw [this]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun m _ => Dp_mul (t := 0) (hH i m) ?_ (by simp))
      (gam_sub_mem h5 (hx i))
    obtain ⟨a, ha⟩ := mem_Dp_zero.1 (hx m)
    obtain ⟨b, hb⟩ := gam_int (l := l) a
    rw [ha, hb]; exact coe_mem _
  · rw [Ne, CharP.cast_eq_zero_iff k l]
    exact Nat.not_dvd_of_pos_of_lt h0 h1
end GlobalTheory.PsiShiftProof
