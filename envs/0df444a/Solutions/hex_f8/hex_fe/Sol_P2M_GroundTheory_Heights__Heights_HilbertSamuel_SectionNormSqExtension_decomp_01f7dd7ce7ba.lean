-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_decomp_01f7dd7ce7ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T01:43:32.608151+00:00
-- url     : https://prove2.me/submissions/fd57d4cb-c514-4542-a6ad-066c0cb3d09c

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Definitions.hex_fc.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionNormSqExtension
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution (d : (∀ k, ι k) → K → ℕ) (G : (∀ k, ι k) → Fin N → MRing ι) (A : HermLine ι) (m : ℕ)
    (F : Finset (MRing ι × (K → ℕ))) (c₀ : ∀ k, ι k) (x : (Σ k, ι k) → ℂ) :
    ‖ev (chartMon c₀ (d c₀)) x‖ ^ 2 * (Qf d G x + Ef A m F x) =
      Rf d x * ∑ j, ‖ev (G c₀ j) x‖ ^ 2 + Uf d G A m F c₀ x := by
  set H := chartMon c₀ (d c₀) with hH
  have hterm : ∀ c j, (fun x' => 1 / Nd (d c) x') x *
      (‖ev (G c₀ j * chartMon c (d c)) x + ev (G c j * H - G c₀ j * chartMon c (d c)) x‖ ^ 2 -
        ‖ev (G c₀ j * chartMon c (d c)) x‖ ^ 2) =
      ‖ev H x‖ ^ 2 * (‖ev (G c j) x‖ ^ 2 / Nd (d c) x) -
        ‖ev (chartMon c (d c)) x‖ ^ 2 / Nd (d c) x * ‖ev (G c₀ j) x‖ ^ 2 := by
    intro c j
    have e : ev (G c₀ j * chartMon c (d c)) x + ev (G c j * H - G c₀ j * chartMon c (d c)) x =
        ev (G c j) x * ev H x := by
      simp only [ev, map_mul, map_sub]
      ring
    rw [e]
    simp only [ev, map_mul, norm_mul, mul_pow]
    ring
  have e1 : (∑ c, ∑ j, (fun x' => 1 / Nd (d c) x') x *
      (‖ev (G c₀ j * chartMon c (d c)) x + ev (G c j * H - G c₀ j * chartMon c (d c)) x‖ ^ 2 -
        ‖ev (G c₀ j * chartMon c (d c)) x‖ ^ 2)) =
      ‖ev H x‖ ^ 2 * Qf d G x - Rf d x * ∑ j, ‖ev (G c₀ j) x‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => hterm c j]
    unfold Qf Rf
    simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_comm
  have e2 : (∑ p ∈ F, (fun x' => A.h x' ^ (2 * m) * ‖ev H x'‖ ^ 2 / Nd p.2 x') x *
      (‖(fun _ => (0 : ℂ)) x + ev p.1 x‖ ^ 2 - ‖(fun _ => (0 : ℂ)) x‖ ^ 2)) = ‖ev H x‖ ^ 2 * Ef A m F x := by
    unfold Ef
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [zero_add, norm_zero]
    ring
  unfold Uf
  rw [← hH, e1, e2]
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
