-- Prove2me | solution 1 for GlobalTheory.PTypicalTangent.delete_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:32.581021+00:00
-- url     : https://prove2.me/submissions/e4beb959-be21-4317-af46-7c8c6430216e

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
import Theorems.hex_31.hex_f0.Thm_GlobalTheory_PTypicalTangent_sumF_good
import Theorems.hex_b0.hex_9d.Thm_GlobalTheory_PTypicalTangent_sumF_lg
import Theorems.hex_63.hex_1e.Thm_GlobalTheory_PTypicalTangent_nsmul_lg
import Theorems.hex_5b.hex_08.Thm_GlobalTheory_PTypicalTangent_sub_exists
import Theorems.hex_df.hex_a6.Thm_GlobalTheory_PTypicalTangent_root_sum
import Theorems.hex_ac.hex_48.Thm_GlobalTheory_PTypicalTangent_root_int
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_c6.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_Sh_isCurve_iff_good
import Theorems.hex_9f.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_Sh_nsmul_coprime_bijective_curves
import Theorems.hex_f5.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Sh_ptAdd_lg
import Theorems.hex_19.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_agree_of_lg
import Theorems.hex_a4.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_lg_rescale
import Theorems.hex_98.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_rescale_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.PTypicalTangent
theorem _root_.solution [IsAlgClosed C] [CharZero C] (G : LogFGL v d) {p : ℕ} (hp : p.Prime)
    (hvp : v (p : C) = 1) {l : ℕ} (hl2 : 2 ≤ l) (hpl : ¬ p ∣ l) {ga : Fin d → PowerSeries C}
    (hg : PTGood v ga) :
    ∃ s : Fin d → PowerSeries C, PTGood v s ∧ PTAgree l s ga ∧ ∀ a m,
      PowerSeries.coeff m (G.lgCurve s a) =
        if l ∣ m then 0 else PowerSeries.coeff m (G.lgCurve ga a) := by
  have hl0 : (l : C) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  haveI : NeZero (l : C) := ⟨hl0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C l
  let g : Fin l → Fin d → PowerSeries C := fun j => rescaleCurve (ζ ^ (j : ℕ)) ga
  have hgg : ∀ j, PTGood v (g j) := fun j =>
    pt_rescale_good (root_int (by omega) hζ.pow_eq_one j) hg
  have hδ := sumF_good G g hgg
  obtain ⟨ε, ⟨hε, hεe⟩, -⟩ := nsmul_coprime_bijective_curves G hp hvp l hpl (G.sumF g) (isCurve_iff_good.2 hδ)
  have hε' := isCurve_iff_good.1 hε
  obtain ⟨s, hs, hse⟩ := sub_exists G hg hε'
  have hlgδ : ∀ a m, PowerSeries.coeff m (G.lgCurve (G.sumF g) a) =
      (if l ∣ m then (l : C) else 0) * PowerSeries.coeff m (G.lgCurve ga a) := by
    intro a m
    rw [sumF_lg G g hgg a, map_sum]
    simp only [g, pt_lg_rescale G _ (fun b => (hg b).1) a, PowerSeries.coeff_rescale]
    rw [← Finset.sum_mul, root_sum hζ m]
  have hlgε : ∀ a m, PowerSeries.coeff m (G.lgCurve ε a) =
      (if l ∣ m then 1 else 0) * PowerSeries.coeff m (G.lgCurve ga a) := by
    intro a m
    have h1 := congrArg (PowerSeries.coeff m) (nsmul_lg G hε' l a)
    rw [hεe, hlgδ, PowerSeries.coeff_smul, smul_eq_mul] at h1
    split_ifs at h1 ⊢ with hd
    · rw [one_mul]; exact (mul_left_cancel₀ hl0 h1).symm
    · rw [zero_mul] at h1 ⊢; exact ((mul_eq_zero.1 h1.symm).resolve_left hl0)
  have hsum : ∀ a, G.lgCurve ga a = G.lgCurve s a + G.lgCurve ε a := fun a => by
    have := ptAdd_lg G (fun b => (hs b).1) (fun b => (hε' b).1) a
    rw [hse] at this
    exact this
  have hlgs : ∀ a m, PowerSeries.coeff m (G.lgCurve s a) =
      if l ∣ m then 0 else PowerSeries.coeff m (G.lgCurve ga a) := by
    intro a m
    have h1 := congrArg (PowerSeries.coeff m) (hsum a)
    rw [map_add, hlgε] at h1
    split_ifs at h1 ⊢ with hd
    · linear_combination -h1
    · linear_combination -h1
  refine ⟨s, hs, ?_, hlgs⟩
  refine pt_agree_of_lg G (fun a => (hs a).1) (fun a => (hg a).1) l fun a e he => ?_
  rw [Finsupp.unique_single e, Finsupp.degree_single] at he
  rw [Finsupp.unique_single e]
  have h2 := hlgs a (e ())
  change PowerSeries.coeff (e ()) (G.lgCurve s a) = PowerSeries.coeff (e ()) (G.lgCurve ga a)
  rw [h2]
  split_ifs with hd
  · have he0 : e () = 0 := Nat.eq_zero_of_dvd_of_lt hd he
    rw [he0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun b => (hg b).1)
      (fun b => (hg b).1) (G.lg_const a)).symm
  · rfl
end GlobalTheory.PTypicalTangent
