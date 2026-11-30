-- Prove2me | solution 1 for GlobalTheory.SepReal.intBounds_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:37:40.662487+00:00
-- url     : https://prove2.me/submissions/f321e528-f90f-4df2-81cc-842f6c6b53f4

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_0d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientIntegralBoundsOfUnitaryLaws
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_SepReal_IntBd_exists_umat
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_SepReal_IntBd_mul_mem
import Theorems.hex_85.hex_73.Thm_GlobalTheory_SepReal_IntBd_inv_facts
import Theorems.hex_f3.hex_79.Thm_GlobalTheory_SepReal_IntBd_hsn_nonneg
import Theorems.hex_d7.hex_aa.Thm_GlobalTheory_SepReal_IntBd_hsn_pos
import Theorems.hex_6a.hex_c0.Thm_GlobalTheory_SepReal_IntBd_coef_conj
import Theorems.hex_11.hex_c4.Thm_GlobalTheory_SepReal_IntBd_decay_real
import Theorems.hex_ca.hex_00.Thm_GlobalTheory_SepReal_IntBd_real_bound
import Theorems.hex_1a.hex_c5.Thm_GlobalTheory_SepReal_IntBd_const_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_65.hex_f1.Thm_GlobalTheory_SepReal_embH_one
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal
open GlobalTheory.SepReal.IntBd
namespace GlobalTheory.SepReal
theorem _root_.solution (hE : EmbLaws) (hBo : Boost) (hP : PowInt) (hD : DecPow) : IntBounds := by
  intro C₀ hC₀
  refine ⟨200 + 80 * C₀, by positivity, ?_⟩
  intro n e ε lam ε' mu B hp H H' _ _ _ _ π σ hπ hσ v₀ hv₀ g₀ hg₀ hg₀n
  obtain ⟨hEmb, hEmul, hEc, hEinv, hcol, -, -, -, hEsq, -, hcolle, hUJ, hsub⟩ := hE n e ε ε' hp.signs
  have hn3 := hp.three_le
  have hB1 : 1 ≤ B := by
    have h01 := hp.wide ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.lt_def])
    have b0 := abs_le.1 (hp.bound.1 ⟨0, by omega⟩)
    have b1 := abs_le.1 (hp.bound.1 ⟨1, by omega⟩)
    linarith
  have hURep := hπ.2.2.1
  have hone : ∀ x ∈ UJset ε, 1 ≤ hsn x := fun x hx => (hUJ x hx).1.trans (hcolle x)
  have hdec : ∀ X ∈ UJset ε, ‖⟪π g₀ v₀, π X (π g₀ v₀)⟫_ℂ‖ ≤
      Real.exp (100 * ((n : ℝ) + 1) ^ 3) * (hsn g₀ ^ (80 * ((n : ℝ) + 1) ^ 2) * hsn X ^ (-(40 * ((n : ℝ) + 1) ^ 2))) := by
    intro X hX
    obtain ⟨hi, hr, hl, -⟩ := inv_facts hg₀
    have hx : g₀⁻¹ * X * g₀ ∈ UJset ε := mul_mem (mul_mem hi hX) hg₀
    rw [coef_conj hURep hg₀ hX]
    have hd := hD (n + 1) ε lam B (by omega) hp.hlam (by have := hp.gap; push_cast; exact this) hp.bound.1 H π hπ v₀ hv₀ _ hx
    push_cast at hd
    refine hd.trans ?_
    gcongr
    have hX' : g₀ * (g₀⁻¹ * X * g₀) * g₀⁻¹ = X := by
      calc g₀ * (g₀⁻¹ * X * g₀) * g₀⁻¹ = (g₀ * g₀⁻¹) * X * (g₀ * g₀⁻¹) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hr, Matrix.one_mul, Matrix.mul_one]
    have hle : hsn X ≤ hsn g₀ ^ 2 * hsn (g₀⁻¹ * X * g₀) := by
      calc hsn X = hsn (g₀ * (g₀⁻¹ * X * g₀) * g₀⁻¹) := by rw [hX']
        _ ≤ hsn (g₀ * (g₀⁻¹ * X * g₀)) * hsn g₀⁻¹ := hsub _ _
        _ ≤ (hsn g₀ * hsn (g₀⁻¹ * X * g₀)) * hsn g₀ := by
          rw [(hUJ g₀ hg₀).2]; exact mul_le_mul_of_nonneg_right (hsub _ _) (hsn_nonneg _)
        _ = hsn g₀ ^ 2 * hsn (g₀⁻¹ * X * g₀) := by ring
    exact decay_real (by linarith [hone _ hx]) (by linarith [hone _ hX]) (by linarith [hone _ hg₀]) hle (by positivity)
      (by ring)
  refine ⟨fun g hg => ?_, Real.exp (100 * ((n : ℝ) + 1) ^ 3) * hsn g₀ ^ (80 * ((n : ℝ) + 1) ^ 2), fun X hX => ?_⟩
  swap
  · refine (hdec X hX).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hsn_nonneg _) _))
    exact Real.rpow_le_rpow_of_exponent_le (hone X hX) (by nlinarith [sq_nonneg ((n : ℝ) + 1)])
  obtain ⟨hgi, hgr, hgl, hgii⟩ := inv_facts hg
  obtain ⟨h₁, hh₁, b, hb, hgb, hbn⟩ := hBo n e ε ε' hp.signs g⁻¹ hgi
  rw [hgii] at hbn
  obtain ⟨u₁, rfl⟩ := exists_umat hh₁
  obtain ⟨-, -, hl1, -⟩ := inv_facts hh₁
  have hb' : b = embH e (umat u₁)⁻¹ * g⁻¹ := by
    rw [hgb, ← Matrix.mul_assoc, ← hEmul, hl1, embH_one, Matrix.one_mul]
  have hbX : ∀ y : Mat n, b * (g * embH e y) = embH e ((umat u₁)⁻¹ * y) := by
    intro y
    rw [hb', hEmul]
    calc embH e (umat u₁)⁻¹ * g⁻¹ * (g * embH e y) = embH e (umat u₁)⁻¹ * (g⁻¹ * g) * embH e y := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hgl, Matrix.mul_one]
  have humul : ∀ y : Formalism.REAL.UJ ε', umat (u₁⁻¹ * y) = (umat u₁)⁻¹ * umat y := fun y => by
    simp [umat, Matrix.coe_units_inv]
  have hc1 : 1 ≤ colLen e g := (hUJ g hg).1
  have hβ1 : 1 ≤ hsn b := hone b hb
  obtain ⟨hPi, hPb⟩ := hP n ε' (4 * (n : ℝ) ^ 2 + 1) (by omega) le_rfl
  have hpt : ∀ y : Formalism.REAL.UJ ε', ‖⟪π g₀ v₀, π (g * embH e (umat y)) (π g₀ v₀)⟫_ℂ‖ ≤
      (Real.exp (100 * ((n : ℝ) + 1) ^ 3) * hsn g₀ ^ (80 * ((n : ℝ) + 1) ^ 2) *
        (3 * ((n : ℝ) + 1)) ^ ((4 * (n : ℝ) ^ 2 + 1) / 2) * colLen e g ^ (-(2 * (n : ℝ) + 7))) *
        hsn (umat (u₁⁻¹ * y)) ^ (-(4 * (n : ℝ) ^ 2 + 1)) := by
    intro y
    have hy : umat y ∈ UJset ε' := y.2
    have hX : g * embH e (umat y) ∈ UJset ε := mul_mem hg (hEmb _ hy)
    refine (hdec _ hX).trans ?_
    have hz : umat (u₁⁻¹ * y) ∈ UJset ε' := (u₁⁻¹ * y).2
    have e1 : hsn (embH e (umat (u₁⁻¹ * y))) ≤ hsn b * hsn (g * embH e (umat y)) := by
      rw [humul, ← hbX]; exact hsub _ _
    have e2 : hsn (umat (u₁⁻¹ * y)) ≤ hsn (embH e (umat (u₁⁻¹ * y))) := by
      have := hEsq (umat (u₁⁻¹ * y))
      nlinarith [hsn_nonneg (umat (u₁⁻¹ * y)), hsn_nonneg (embH e (umat (u₁⁻¹ * y)))]
    have hrb := real_bound n hc1 (by rw [← hcol g (umat y)]; exact hcolle _) (hsn_pos (by omega) hz)
      (by linarith : (0 : ℝ) < hsn b) (e2.trans e1) hbn
    calc Real.exp (100 * ((n : ℝ) + 1) ^ 3) * (hsn g₀ ^ (80 * ((n : ℝ) + 1) ^ 2) *
          hsn (g * embH e (umat y)) ^ (-(40 * ((n : ℝ) + 1) ^ 2)))
        ≤ Real.exp (100 * ((n : ℝ) + 1) ^ 3) * (hsn g₀ ^ (80 * ((n : ℝ) + 1) ^ 2) *
          ((3 * ((n : ℝ) + 1)) ^ ((4 * (n : ℝ) ^ 2 + 1) / 2) * colLen e g ^ (-(2 * (n : ℝ) + 7)) *
            hsn (umat (u₁⁻¹ * y)) ^ (-(4 * (n : ℝ) ^ 2 + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrb (Real.rpow_nonneg (hsn_nonneg _) _)) (Real.exp_pos _).le
      _ = _ := by ring
  have hcont : Continuous (fun y : Formalism.REAL.UJ ε' => ⟪π g₀ v₀, π (g * embH e (umat y)) (π g₀ v₀)⟫_ℂ) := by
    have hcu : Continuous (fun y : Formalism.REAL.UJ ε' => umat y) := Units.continuous_val.comp continuous_subtype_val
    have hc1' : Continuous (fun y : Formalism.REAL.UJ ε' => g * embH e (umat y)) := continuous_const.mul (hEc.comp hcu)
    have hc2 : Continuous (fun y : Formalism.REAL.UJ ε' => π (g * embH e (umat y)) (π g₀ v₀)) :=
      (hURep.2.2 (π g₀ v₀)).comp_continuous hc1' (fun y => mul_mem hg (hEmb _ y.2))
    exact continuous_const.inner hc2
  have hDint : Integrable (fun y : Formalism.REAL.UJ ε' =>
      (Real.exp (100 * ((n : ℝ) + 1) ^ 3) * hsn g₀ ^ (80 * ((n : ℝ) + 1) ^ 2) *
        (3 * ((n : ℝ) + 1)) ^ ((4 * (n : ℝ) ^ 2 + 1) / 2) * colLen e g ^ (-(2 * (n : ℝ) + 7))) *
        hsn (umat (u₁⁻¹ * y)) ^ (-(4 * (n : ℝ) ^ 2 + 1))) (muG ε') :=
    (hPi.comp_mul_left u₁⁻¹).const_mul _
  have hfi := Integrable.mono' hDint hcont.aestronglyMeasurable (ae_of_all _ hpt)
  refine ⟨hfi, ?_⟩
  have hcb := const_bound n hC₀ hB1 (hone g₀ hg₀) hg₀n
  have hvol : 0 ≤ (muG ε' (nbh ε' (1 / 4))).toReal := ENNReal.toReal_nonneg
  have hK0 : 0 ≤ Real.exp (100 * ((n : ℝ) + 1) ^ 3) * hsn g₀ ^ (80 * ((n : ℝ) + 1) ^ 2) *
        (3 * ((n : ℝ) + 1)) ^ ((4 * (n : ℝ) ^ 2 + 1) / 2) * colLen e g ^ (-(2 * (n : ℝ) + 7)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hsn_nonneg _) _)) (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (by linarith) _)
  have hcr : 0 ≤ colLen e g ^ (-(2 * (n : ℝ) + 7)) := Real.rpow_nonneg (by linarith) _
  calc ∫ y, ‖⟪π g₀ v₀, π (g * embH e (umat y)) (π g₀ v₀)⟫_ℂ‖ ∂muG ε'
      ≤ ∫ y, (Real.exp (100 * ((n : ℝ) + 1) ^ 3) * hsn g₀ ^ (80 * ((n : ℝ) + 1) ^ 2) *
        (3 * ((n : ℝ) + 1)) ^ ((4 * (n : ℝ) ^ 2 + 1) / 2) * colLen e g ^ (-(2 * (n : ℝ) + 7))) *
        hsn (umat (u₁⁻¹ * y)) ^ (-(4 * (n : ℝ) ^ 2 + 1)) ∂muG ε' := integral_mono hfi.norm hDint hpt
    _ = (Real.exp (100 * ((n : ℝ) + 1) ^ 3) * hsn g₀ ^ (80 * ((n : ℝ) + 1) ^ 2) *
        (3 * ((n : ℝ) + 1)) ^ ((4 * (n : ℝ) ^ 2 + 1) / 2) * colLen e g ^ (-(2 * (n : ℝ) + 7))) *
        ∫ y, hsn (umat y) ^ (-(4 * (n : ℝ) ^ 2 + 1)) ∂muG ε' := by
      rw [integral_const_mul, integral_mul_left_eq_self (fun y => hsn (umat y) ^ (-(4 * (n : ℝ) ^ 2 + 1))) u₁⁻¹]
    _ ≤ (Real.exp (100 * ((n : ℝ) + 1) ^ 3) * hsn g₀ ^ (80 * ((n : ℝ) + 1) ^ 2) *
        (3 * ((n : ℝ) + 1)) ^ ((4 * (n : ℝ) ^ 2 + 1) / 2) * colLen e g ^ (-(2 * (n : ℝ) + 7))) *
        (Real.exp (10 * (n : ℝ) ^ 2) * (muG ε' (nbh ε' (1 / 4))).toReal) :=
      mul_le_mul_of_nonneg_left hPb hK0
    _ = (Real.exp (100 * ((n : ℝ) + 1) ^ 3) * hsn g₀ ^ (80 * ((n : ℝ) + 1) ^ 2) *
        (3 * ((n : ℝ) + 1)) ^ ((4 * (n : ℝ) ^ 2 + 1) / 2) * Real.exp (10 * (n : ℝ) ^ 2)) *
        ((muG ε' (nbh ε' (1 / 4))).toReal * colLen e g ^ (-(2 * (n : ℝ) + 7))) := by ring
    _ ≤ big (200 + 80 * C₀) n B * ((muG ε' (nbh ε' (1 / 4))).toReal * colLen e g ^ (-(2 * (n : ℝ) + 7))) :=
      mul_le_mul_of_nonneg_right hcb (mul_nonneg hvol hcr)
    _ = _ := by ring
end GlobalTheory.SepReal
