-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_proof_4b804aa3d2a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:42:34.710654+00:00
-- url     : https://prove2.me/submissions/15c25bde-1cfa-4984-8632-7df55804a4c1

import Mathlib
import Definitions.hex_62.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerHeightsirational
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_3e.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartDenominator
import Definitions.hex_88.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNefGeneric
import Definitions.hex_01.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerHeightsirational
import Theorems.hex_4d.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_mem_chartLat_iff_64167627490b
import Theorems.hex_8c.hex_03.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_InLat_congr_f934df5fcd8c
import Theorems.hex_9f.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_InLat_mul_82b708e9c7f4
import Theorems.hex_9b.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_InLat_pow_8f2f9128064a
import Theorems.hex_ac.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_inLat_prod_31bffa760325
import Theorems.hex_d2.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_aeval_scale_c2852844d441
import Theorems.hex_a6.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_exists_chart_aa5e2e546c8a
import Theorems.hex_4e.hex_65.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_exists_form_of_mem_closure_69ec2d25bd31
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
noncomputable section
open PowerHeightsirational
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PowerHeightsirational
theorem _root_.solution (hN : GeneratedNefGeneric.Statement) (hK : KodairaGeneric.Statement)
    (hC : ChartDenominator.Statement) : PowerHeightsirational.Statement := by
  intro K _ _ ι _ Ω _ _ y D a q w hD hV hB hw hgen hdeg
  obtain ⟨c0, hc0⟩ := exists_chart hV
  obtain ⟨k, e, hk, he0, heQ⟩ := hK K ι Ω y D a hD hV hB (hN K ι Ω y D a q w hV hw hgen) hdeg
  obtain ⟨n, hn, hne⟩ := hC K ι Ω y _ 1 e heQ
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u, -, hu⟩ := hgen c0 hc0
    simp [hcon] at hu
  refine ⟨k, fun m hm N v hv => ?_⟩
  have hE0 : (n : Ω) * e * w j ^ (m - k) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) he0) (pow_ne_zero _ hj)
  have hEl : InLat y ((fun κ => (k : ℤ) * a κ - 1) + (m - k) • fun κ => (1 : ℤ) * a κ)
      ((n : Ω) * e * w j ^ (m - k)) := by
    have h1 : InLat y (fun κ => (k : ℤ) * a κ - 1) ((n : Ω) * e) :=
      (mem_chartLat_iff.mp hne).congr (by funext κ; simp)
    exact h1.mul ((mem_chartLat_iff.mp (hw j)).pow _)
  have hsec : ∀ f : ∀ κ, ι κ,
      (n : Ω) * e * w j ^ (m - k) * ∏ κ, y ⟨κ, f κ⟩ ∈ AddSubgroup.closure (Set.range v) := by
    intro f
    rw [hv, mem_chartLat_iff]
    refine (hEl.mul (inLat_prod y f)).congr ?_
    funext κ
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply]
    have hmk : ((m - k : ℕ) : ℤ) = (m : ℤ) - k := by omega
    rw [nsmul_eq_mul, hmk]
    ring
  have hrat : ∀ p : Σ κ, ι κ, y p / y ⟨p.1, c0 p.1⟩ ∈ blockFrac (addBlock y v) none := by
    rintro ⟨κ0, i⟩
    obtain ⟨g1, hg1, hv1⟩ := exists_form_of_mem_closure y v (hsec (Function.update c0 κ0 i))
    obtain ⟨g2, hg2, hv2⟩ := exists_form_of_mem_closure y v (hsec c0)
    refine ⟨1, g1, g2, hg1, hg2, ?_, ?_⟩
    · rw [hv2]
      exact mul_ne_zero hE0 (Finset.prod_ne_zero_iff.mpr fun κ _ => hc0 κ)
    · rw [hv1, hv2]
      have h1 : ∏ κ, y ⟨κ, Function.update c0 κ0 i κ⟩ =
          y ⟨κ0, i⟩ * ∏ κ ∈ Finset.univ.erase κ0, y ⟨κ, c0 κ⟩ := by
        rw [← Finset.mul_prod_erase Finset.univ (fun κ => y ⟨κ, Function.update c0 κ0 i κ⟩)
          (Finset.mem_univ κ0)]
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun κ hκ => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hκ)]
      have h2 : ∏ κ, y ⟨κ, c0 κ⟩ = y ⟨κ0, c0 κ0⟩ * ∏ κ ∈ Finset.univ.erase κ0, y ⟨κ, c0 κ⟩ :=
        (Finset.mul_prod_erase Finset.univ (fun κ => y ⟨κ, c0 κ⟩) (Finset.mem_univ κ0)).symm
      rw [h1, h2]
      have := hc0 κ0
      field_simp
  have hall : ∀ s : Ω, s ∈ blockFrac (addBlock y v) none := by
    intro s
    obtain ⟨d, g, h, hg, hh, hh0, hgh⟩ := hB s
    have hmem : ∀ f : MRing ι, aeval (fun p => y p / y ⟨p.1, c0 p.1⟩) f ∈ blockFrac (addBlock y v) none := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C r =>
        rw [aeval_C, algebraMap_int_eq, eq_intCast]
        exact intCast_mem _ r
      | add f1 f2 h1 h2 => rw [map_add]; exact add_mem h1 h2
      | mul_X f p h1 => rw [map_mul, aeval_X]; exact mul_mem h1 (hrat p)
    have hy : (fun p : Σ κ, ι κ => y ⟨p.1, c0 p.1⟩ * (y p / y ⟨p.1, c0 p.1⟩)) = y := by
      funext p
      have := hc0 p.1
      field_simp
    have eg := aeval_scale hg (fun κ => y ⟨κ, c0 κ⟩) (fun p => y p / y ⟨p.1, c0 p.1⟩)
    have eh := aeval_scale hh (fun κ => y ⟨κ, c0 κ⟩) (fun p => y p / y ⟨p.1, c0 p.1⟩)
    rw [hy] at eg eh
    have hΛ : (∏ κ, y ⟨κ, c0 κ⟩ ^ d κ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun κ _ => pow_ne_zero _ (hc0 κ)
    have hh0' : aeval (fun p => y p / y ⟨p.1, c0 p.1⟩) h ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at eh
      exact hh0 eh
    have hs : s = aeval (fun p => y p / y ⟨p.1, c0 p.1⟩) g / aeval (fun p => y p / y ⟨p.1, c0 p.1⟩) h := by
      rw [eq_div_iff hh0']
      apply mul_left_cancel₀ hΛ
      rw [← eg, hgh, eh]
      ring
    rw [hs]
    exact div_mem (hmem g) (hmem h)
  intro d g h hg hh hh0
  obtain ⟨t, g', h', hg', hh', hh0', he⟩ := hall (aeval (addBlock y v) g / aeval (addBlock y v) h)
  refine ⟨t, g', h', hg', hh', hh0', ?_⟩
  rw [he]
  field_simp
end PowerHeightsirational
end GroundTheory.Heights₂.Heights.HilbertSamuel
