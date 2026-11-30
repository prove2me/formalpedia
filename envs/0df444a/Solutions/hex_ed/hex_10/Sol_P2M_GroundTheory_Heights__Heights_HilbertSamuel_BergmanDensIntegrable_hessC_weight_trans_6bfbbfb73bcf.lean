-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_hessC_weight_trans_6bfbbfb73bcf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:12:47.738482+00:00
-- url     : https://prove2.me/submissions/7dc80f23-9a82-4bf4-a7ef-f29767a911f0

import Mathlib
import Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensIntegrable
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_60.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensIntegrable
import Theorems.hex_36.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_weight_contDiffOn_962fe1dd6b69
import Theorems.hex_9c.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_trans_source_eq_49befebfdac6
import Theorems.hex_cc.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_trans_target_eq_5dcb484ffc5e
import Theorems.hex_ca.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_trans_analytic_955ba0bd93b0
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_07.hex_38.Thm_ReciprocityTheory_AnForm_A_hessC_add_log_norm
import Theorems.hex_9d.hex_88.Thm_ReciprocityTheory_AnForm_A_hessC_comp
import Theorems.hex_7e.hex_f2.Thm_ReciprocityTheory_AnForm_M_hessCGerm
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ENNReal ContDiff ComplexConjugate Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensIntegrable
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensIntegrable
theorem _root_.solution {L : HolLineBundle A} (W : Weight L) (j k : Fin A.n) {y : Fin D → ℂ}
    (hy : y ∈ ((A.chart j).symm.trans (A.chart k)).source) :
    hessC (W.φ j ∘ (A.chart j).symm) y =
      (jacC ((A.chart j).symm.trans (A.chart k)) y)ᵀ *
        hessC (W.φ k ∘ (A.chart k).symm) (((A.chart j).symm.trans (A.chart k)) y) *
        (jacC ((A.chart j).symm.trans (A.chart k)) y).map (starRingEnd ℂ) := by
  set T := (A.chart j).symm.trans (A.chart k) with hT
  have hy' : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart k).source := by
    rwa [← trans_source_eq]
  have hyS : (A.chart j).symm y ∈ (A.chart j).source ∩ (A.chart k).source :=
    ⟨(A.chart j).map_target hy'.1, hy'.2⟩
  have hTan : AnalyticAt ℂ T y := trans_analytic j k y hy
  have hTy : T y ∈ (A.chart k).target := T.map_source hy |> fun h => by
    rw [trans_target_eq] at h; exact h.1
  have hψ : ContDiffAt ℝ 2 (W.φ k ∘ (A.chart k).symm) (T y) :=
    ((weight_contDiffOn W k).contDiffAt ((A.chart k).open_target.mem_nhds hTy)).of_le
      (by first | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤) | simp | exact WithTop.coe_le_coe.2 le_top)
  have hTc : ContDiffAt ℝ 2 T y := (hTan.contDiffAt (n := 2)).restrict_scalars ℝ
  have hφ : ContDiffAt ℝ 2 ((W.φ k ∘ (A.chart k).symm) ∘ T) y := hψ.comp y hTc
  set g : (Fin D → ℂ) → ℂ := fun w => L.g j k ((A.chart j).symm w) ^ 2 with hg
  have hgan : AnalyticAt ℂ g y := (L.holo j k j y ⟨hy'.1, hyS⟩).pow 2
  have hg0 : g y ≠ 0 := pow_ne_zero 2 (L.ne_zero j k _ hyS)
  have hev : (W.φ j ∘ (A.chart j).symm) =ᶠ[𝓝 y]
      fun w => ((W.φ k ∘ (A.chart k).symm) ∘ T) w + Real.log ‖g w‖ := by
    filter_upwards [T.open_source.mem_nhds hy] with w hw
    rw [trans_source_eq] at hw
    have hwS : (A.chart j).symm w ∈ (A.chart j).source ∩ (A.chart k).source :=
      ⟨(A.chart j).map_target hw.1, hw.2⟩
    simp only [Function.comp_apply, hT, OpenPartialHomeomorph.coe_trans, hg, norm_pow,
      (A.chart k).left_inv hw.2]
    exact W.compat j k _ hwS
  rw [hessCGerm _ _ y hev, hessC_add_log_norm _ g y hφ hgan hg0, hessC_comp _ _ y hTan hψ]
end GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensIntegrable
