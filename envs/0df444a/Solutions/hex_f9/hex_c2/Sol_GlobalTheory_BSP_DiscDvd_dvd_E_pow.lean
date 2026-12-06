-- Prove2me | solution 1 for GlobalTheory.BSP.DiscDvd.dvd_E_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:04:42.88688+00:00
-- url     : https://prove2.me/submissions/59b74a98-7463-44b9-8985-60f90e036682

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_a1.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscCoefficientsTopologicallyFree
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasis
import Definitions.hex_82.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisin
import Definitions.hex_54.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPolyEqZeroOfDiscDvd
import Definitions.hex_6c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOneProperties
import Definitions.hex_b8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinClosedDiscNormMulMultiplicative
import Definitions.hex_4e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDvdOfClosedDiscDvdEisensteinPow
import Theorems.hex_58.hex_2d.Thm_GlobalTheory_BSP_DiscDvd_dvd_E
import Theorems.hex_fa.hex_18.Thm_GlobalTheory_BSP_DiscDvd_toDisc_inj
import Theorems.hex_42.hex_cc.Thm_GlobalTheory_BSP_DiscDvd_mem_nzd
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscDvd
variable {l : ℕ} [Fact l.Prime] {K : FinExt l}
namespace GlobalTheory.BSP.DiscDvd
theorem _root_.solution (bk : BK K) (m : ℕ) : ∀ s : bk.S,
    toDisc l (X : bk.S) bk.ρ₀ bk.E ^ m ∣ toDisc l (X : bk.S) bk.ρ₀ s → bk.E ^ m ∣ s := by
  induction m with
  | zero => intro s _; rw [pow_zero]; exact one_dvd _
  | succ m ih =>
    intro s h
    obtain ⟨s', rfl⟩ := dvd_E bk s ((dvd_pow_self _ (Nat.succ_ne_zero m)).trans h)
    obtain ⟨z, hz⟩ := h
    have hE : toDisc l (X : bk.S) bk.ρ₀ bk.E ≠ 0 := fun h0 =>
      bk.E_ne_zero (toDisc_inj bk (h0.trans (map_zero _).symm))
    rw [map_mul, pow_succ', mul_assoc] at hz
    have := (mul_cancel_left_mem_nonZeroDivisors (mem_nzd bk hE)).1 hz
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih s' ⟨z, this⟩)
end GlobalTheory.BSP.DiscDvd
