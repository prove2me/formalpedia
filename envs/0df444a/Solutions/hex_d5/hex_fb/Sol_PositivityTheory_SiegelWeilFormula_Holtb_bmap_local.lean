-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Holtb.bmap_local
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:59:54.635815+00:00
-- url     : https://prove2.me/submissions/5e1099e8-459e-494a-b008-11b8175e8ef4

import Mathlib
import Definitions.hex_e4.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContinuousQuad
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
import Definitions.hex_a7.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionUnipotentInvariant
import Definitions.hex_ac.hex_0f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HolomorphicTheta_ContinuousWeightFactor
import Theorems.hex_b6.hex_77.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_ImM_add
import Theorems.hex_e4.hex_99.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_ReM_ImM
import Theorems.hex_49.hex_a2.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_ReM_herm
import Theorems.hex_e3.hex_fe.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_dom_iff
import Theorems.hex_46.hex_b5.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_eig_bounds
import Theorems.hex_6d.hex_f4.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_mem_dom_of
import Theorems.hex_a3.hex_7d.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_norm_ImM_le
import Theorems.hex_a1.hex_e4.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_norm_ReM_le
import Theorems.hex_4b.hex_9a.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_norm_form_le
import Theorems.hex_67.hex_5c.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_posdef_factor
import Theorems.hex_51.hex_eb.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_re_form_smul
import Theorems.hex_76.hex_46.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_nm
import Theorems.hex_c3.hex_d4.Thm_PositivityTheory_Rg_Sw_LVs_HolB_inG_mul
import Theorems.hex_9b.hex_e2.Thm_PositivityTheory_Rg_Sw_LVs_HolB_inG_upper
import Theorems.hex_91.hex_59.Thm_PositivityTheory_SiegelWeilFormula_Holtb_negConj_mem
import Theorems.hex_18.hex_79.Thm_PositivityTheory_SiegelWeilFormula_Holtb_negConj_negConj
import Theorems.hex_92.hex_cd.Thm_PositivityTheory_SiegelWeilFormula_Holtb_norm_negConj_sub
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}
theorem posdef_margin {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.PosDef) :
    ∃ m > 0, ∀ v : Fin n → ℂ, m * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (Y *ᵥ v)).re := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · refine ⟨1, one_pos, fun v => ?_⟩
    have : v = 0 := Subsingleton.elim _ _
    subst this
    simp
  · have hcpt : IsCompact (Metric.sphere (0 : Fin n → ℂ) 1) := isCompact_sphere 0 1
    obtain ⟨i₀⟩ := hn
    have hne : (Metric.sphere (0 : Fin n → ℂ) 1).Nonempty := by
      refine ⟨Pi.single i₀ 1, ?_⟩
      rw [mem_sphere_zero_iff_norm]
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
        by_cases h : i = i₀ <;> simp [h, Pi.single_apply]
      · simpa using norm_le_pi_norm (Pi.single i₀ (1 : ℂ) : Fin n → ℂ) i₀
    have hcont : Continuous fun v : Fin n → ℂ => (star v ⬝ᵥ (Y *ᵥ v)).re :=
      Complex.continuous_re.comp ((continuous_id.star).dotProduct (continuous_const.matrix_mulVec continuous_id))
    obtain ⟨v₀, hv₀, hmin⟩ := hcpt.exists_isMinOn hne hcont.continuousOn
    have hv₀ne : v₀ ≠ 0 := by
      rintro rfl
      simp at hv₀
    have hpos : 0 < (star v₀ ⬝ᵥ (Y *ᵥ v₀)).re := (Complex.lt_def.mp (hY.dotProduct_mulVec_pos hv₀ne)).1
    refine ⟨_, hpos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hc0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hc0.ne']
      have h1 : (star v₀ ⬝ᵥ (Y *ᵥ v₀)).re ≤ (star (((‖v‖⁻¹ : ℝ) : ℂ) • v) ⬝ᵥ (Y *ᵥ (((‖v‖⁻¹ : ℝ) : ℂ) • v))).re :=
        hmin hu
      rw [re_form_smul] at h1
      have h2 : ‖v‖⁻¹ ^ 2 * ‖v‖ ^ 2 = 1 := by field_simp
      calc (star v₀ ⬝ᵥ (Y *ᵥ v₀)).re * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ ^ 2 * (star v ⬝ᵥ (Y *ᵥ v)).re) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (star v ⬝ᵥ (Y *ᵥ v)).re := by rw [mul_comm, ← mul_assoc, mul_comm (‖v‖ ^ 2), h2, one_mul]
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}
theorem zOf_surj_bdd' (W₀ : Fin n → Fin n → ℂ) (hW₀ : W₀ ∈ Dom n) : ∃ r > 0, Metric.closedBall W₀ r ⊆ Dom n ∧
    ∃ S : Set (GR n), IsCompact S ∧ ∀ W ∈ Metric.closedBall W₀ r, ∃ y ∈ S, zOf y = W := by
  obtain ⟨m, hm, hmarg⟩ := posdef_margin ((dom_iff W₀).mp hW₀)
  set r : ℝ := m / (2 * ((n : ℝ) ^ 2 + 1)) with hr_def
  have hr : 0 < r := by positivity
  have hnr : (n : ℝ) ^ 2 * r ≤ m / 2 := by
    rw [hr_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n : ℝ)]
  have key : ∀ W ∈ Metric.closedBall W₀ r, ∀ v : Fin n → ℂ, m / 2 * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (ImM W *ᵥ v)).re := by
    intro W hW v
    have hWd : ‖W - W₀‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hW
    have hsplit : ImM W = ImM W₀ + ImM (W - W₀) := by rw [← ImM_add]; congr 1; abel
    have h1 := hmarg v
    have h2 : ‖star v ⬝ᵥ (ImM (W - W₀) *ᵥ v)‖ ≤ (n : ℝ) ^ 2 * r * ‖v‖ ^ 2 := by
      calc _ ≤ (n : ℝ) ^ 2 * ‖toP (ImM (W - W₀))‖ * ‖v‖ ^ 2 := norm_form_le (toP (ImM (W - W₀))) v
        _ ≤ (n : ℝ) ^ 2 * r * ‖v‖ ^ 2 := by
            gcongr
            exact (norm_ImM_le _).trans hWd
    have h4 := (abs_le.mp ((Complex.abs_re_le_norm _).trans h2)).1
    have h5 : (n : ℝ) ^ 2 * r * ‖v‖ ^ 2 ≤ m / 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hnr (sq_nonneg _)
    rw [hsplit, add_mulVec, dotProduct_add, Complex.add_re]
    linarith
  have hball : Metric.closedBall W₀ r ⊆ Dom n := fun W hW => mem_dom_of W (m / 2) (by positivity) (key W hW)
  refine ⟨r, hr, hball, ?_⟩
  set R1 : ℝ := ‖W₀‖ + r with hR1
  set Δ : ℝ := Real.sqrt ((n : ℝ) ^ 2 * R1) with hΔ
  set δ : ℝ := Real.sqrt (m / 2 / n) with hδ
  have hR1n : 0 ≤ R1 := by positivity
  set P' : Set ((Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ)) :=
    {p | (Matrix.of p.1)ᴴ = Matrix.of p.1} ∩ {p | Matrix.of p.2.2 * Matrix.of p.2.1 = 1} ∩
      {p | Matrix.of p.2.1 * Matrix.of p.2.2 = 1} ∩ {p | ‖p.1‖ ≤ R1} ∩ {p | ‖p.2.1‖ ≤ Δ} ∩ {p | ‖p.2.2‖ ≤ δ⁻¹}
    with hP'
  have hc1 : Continuous fun p : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) => Matrix.of p.1 :=
    continuous_fst
  have hc2 : Continuous fun p : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) => Matrix.of p.2.1 :=
    continuous_fst.comp continuous_snd
  have hc3 : Continuous fun p : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) => Matrix.of p.2.2 :=
    continuous_snd.comp continuous_snd
  have hclosed : IsClosed P' := by
    refine ((((( isClosed_eq hc1.matrix_conjTranspose hc1).inter (isClosed_eq (hc3.matrix_mul hc2) continuous_const)).inter
      (isClosed_eq (hc2.matrix_mul hc3) continuous_const)).inter (isClosed_le (continuous_norm.comp continuous_fst)
      continuous_const)).inter (isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_snd))
      continuous_const)).inter (isClosed_le (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const)
  have hbdd : Bornology.IsBounded P' := by
    refine (Metric.isBounded_closedBall (x := 0) (r := R1 + Δ + δ⁻¹)).subset fun p hp => ?_
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, h1⟩, h2⟩, h3⟩ := hp
    simp only [Set.mem_setOf_eq] at h1 h2 h3
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    have hΔ0 : 0 ≤ Δ := Real.sqrt_nonneg _
    have hδ0 : 0 ≤ δ⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    refine max_le ?_ (max_le ?_ ?_) <;> linarith
  have hcpt : IsCompact P' := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  haveI : CompactSpace P' := isCompact_iff_compactSpace.mp hcpt
  let Ψ : P' → GR n := fun p => mkGR (nU (Matrix.of p.1.1) * mab (Matrix.of p.1.2.1) (Matrix.of p.1.2.2))
    (inG_nm p.2.1.1.1.1.1 p.2.1.1.1.1.2)
  have hval : Continuous fun p : P' => nU (Matrix.of p.1.1) * mab (Matrix.of p.1.2.1) (Matrix.of p.1.2.2) := by
    have g1 : Continuous fun p : P' => Matrix.of p.1.1 := hc1.comp continuous_subtype_val
    have g2 : Continuous fun p : P' => Matrix.of p.1.2.1 := hc2.comp continuous_subtype_val
    have g3 : Continuous fun p : P' => Matrix.of p.1.2.2 := hc3.comp continuous_subtype_val
    exact (continuous_const.matrix_fromBlocks g1 continuous_const continuous_const).matrix_mul
      (g2.matrix_fromBlocks continuous_const continuous_const g3.matrix_conjTranspose)
  have hΨ : Continuous Ψ := by
    refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨hval, ?_⟩)
    exact ((continuous_const.matrix_mul hval.matrix_conjTranspose).matrix_mul continuous_const)
  refine ⟨Set.range Ψ, isCompact_range hΨ, fun W hW => ?_⟩
  have hY : (ImM W).PosDef := (dom_iff W).mp (hball hW)
  obtain ⟨U, d, hU, hd, hdl, haa, hab, hba⟩ := posdef_factor hY
  have hWn : ‖W‖ ≤ R1 := by
    have : ‖W‖ ≤ ‖W₀‖ + ‖W - W₀‖ := by
      calc ‖W‖ = ‖W₀ + (W - W₀)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hWd : ‖W - W₀‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hW
    linarith
  have heig := fun j => eig_bounds hY (m / 2) R1 (by positivity) (key W hW) ((norm_ImM_le W).trans hWn) j
  have hdΔ : ∀ j, d j ≤ Δ := fun j => by
    rw [← Real.sqrt_sq (hd j).le, hdl j]
    exact Real.sqrt_le_sqrt (heig j).2
  have hdδ : ∀ j, (d j)⁻¹ ≤ δ⁻¹ := fun j => by
    have hn : (0 : ℝ) < n := by
      have : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr ⟨j⟩
      simpa using this
    have hδpos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have : δ ≤ d j := by
      rw [← Real.sqrt_sq (hd j).le, hdl j]
      exact Real.sqrt_le_sqrt (heig j).1
    exact (inv_le_inv₀ (hd j) hδpos).mpr this
  set a : Matrix (Fin n) (Fin n) ℂ := U * diagonal (fun j => (d j : ℂ)) with ha
  set b : Matrix (Fin n) (Fin n) ℂ := diagonal (fun j => ((d j)⁻¹ : ℂ)) * star U with hb
  have hUe : ∀ i j, ‖U i j‖ ≤ 1 := fun i j => entry_norm_bound_of_unitary hU i j
  have hp : (toP (ReM W), toP a, toP b) ∈ P' := by
    refine ⟨⟨⟨⟨⟨ReM_herm W, hba⟩, hab⟩, (norm_ReM_le W).trans hWn⟩, ?_⟩, ?_⟩
    · show ‖toP a‖ ≤ Δ
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      show ‖a i j‖ ≤ Δ
      rw [ha, mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd j)]
      calc ‖U i j‖ * d j ≤ 1 * d j := mul_le_mul_of_nonneg_right (hUe i j) (hd j).le
        _ ≤ Δ := by rw [one_mul]; exact hdΔ j
    · show ‖toP b‖ ≤ δ⁻¹
      refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))).2 fun i =>
        (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))).2 fun j => ?_
      show ‖b i j‖ ≤ δ⁻¹
      rw [hb, diagonal_mul, norm_mul, star_apply, norm_star]
      rw [show ‖((d i)⁻¹ : ℂ)‖ = (d i)⁻¹ by
        rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hd i))]]
      calc (d i)⁻¹ * ‖U j i‖ ≤ (d i)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hUe j i) (inv_nonneg.mpr (hd i).le)
        _ ≤ δ⁻¹ := by rw [mul_one]; exact hdδ i
  refine ⟨Ψ ⟨_, hp⟩, Set.mem_range_self _, ?_⟩
  show zOf (mkGR (nU (ReM W) * mab a b) (inG_nm (ReM_herm W) hba)) = W
  rw [zOf_nm (ReM_herm W) hab hba, haa, ReM_ImM]
  rfl
end PositivityTheory.Rg.Sw.HSt.HolTPf
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Metric Set Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Holtb
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.HSt.HolTPf
variable {n : ℕ}
theorem solution (q : ℕ) (W₀ : Fin n → Fin n → ℂ) (hW₀ : W₀ ∈ Dom n) : ∃ r > 0, closedBall W₀ r ⊆ Dom n ∧
    ∃ S : Set (GR n), IsCompact S ∧ ∀ W ∈ closedBall W₀ r, ∃ y ∈ S, (bmap q y : Fin n → Fin n → ℂ) = W := by
  by_cases hq : q = 0
  · obtain ⟨r, hr, hsub, S, hS, hcov⟩ := zOf_surj_bdd' W₀ hW₀
    refine ⟨r, hr, hsub, S, hS, fun W hW => ?_⟩
    obtain ⟨y, hy, hyW⟩ := hcov W hW
    refine ⟨y, hy, ?_⟩
    unfold bmap
    rw [if_pos hq]
    exact hyW
  · obtain ⟨r, hr, hsub, S, hS, hcov⟩ := zOf_surj_bdd' (negConj W₀) (negConj_mem hW₀)
    have key : ∀ W ∈ closedBall W₀ r, negConj W ∈ closedBall (negConj W₀) r := by
      intro W hW
      rw [mem_closedBall, dist_eq_norm] at hW ⊢
      exact (norm_negConj_sub W W₀).trans hW
    refine ⟨r, hr, fun W hW => ?_, S, hS, fun W hW => ?_⟩
    · have h := negConj_mem (hsub (key W hW))
      rwa [negConj_negConj] at h
    · obtain ⟨y, hy, hyW⟩ := hcov (negConj W) (key W hW)
      refine ⟨y, hy, ?_⟩
      unfold bmap
      rw [if_neg hq, hyW]
      funext i j
      show -star (negConj W j i) = W i j
      simp [negConj]
