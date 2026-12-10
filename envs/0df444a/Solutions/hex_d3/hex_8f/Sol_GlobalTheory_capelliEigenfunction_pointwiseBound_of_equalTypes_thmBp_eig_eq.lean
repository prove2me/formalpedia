-- Prove2me | solution 1 for GlobalTheory.capelliEigenfunction_pointwiseBound_of_equalTypes.thmBp_eig_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:49:08.986572+00:00
-- url     : https://prove2.me/submissions/7d5bea45-b26d-4e7b-b92b-677341180a83

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_0a.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cut_BPEq
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerShiftedPlacesExistProofStatement
import Definitions.hex_2f.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GridsAtPlaceLongCutNormaliserPositiveStatement
import Definitions.hex_09.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenfunctionBoundThreePlacesStatement
import Definitions.hex_03.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenfunctionPointwiseBoundOfEqualTypes
import Theorems.hex_7d.hex_a1.Thm_GlobalTheory_capelliEigenfunction_pointwiseBound_of_equalTypes_gridNum_update
import Theorems.hex_68.hex_2f.Thm_GlobalTheory_capelliEigenfunction_pointwiseBound_of_equalTypes_decay_le
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_3b.hex_65.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_t1
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_6a.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pp
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_09.hex_02.Thm_GlobalTheory_T_capelli_eigenfunction_bound_three_places
import Theorems.hex_e0.hex_45.Thm_GlobalTheory_T_grids_at_place_longCut_normaliserPositive
import Theorems.hex_9a.hex_eb.Thm_GlobalTheory_T_wignerShiftedPlacesExist_proof
import Theorems.hex_88.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc1
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.capelliEigenfunction_pointwiseBound_of_equalTypes
namespace GlobalTheory.capelliEigenfunction_pointwiseBound_of_equalTypes
theorem _root_.solution : GlobalTheory.HCXi.BesselXiIntegrable → P5.ThmPActualCpt → NFTopDomAll → ∀ C C₃ C₀ : ℝ, 0 ≤ C → 0 ≤ C₃ → 0 ≤ C₀ → ∃ C₄ Cc : ℝ, ∀ (P : M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (b c A₀ : ℝ) (n₀ p₀ : ℕ) (lam lam' : Fin (2 * P.r + P.k + 1) → ℝ), StdNum C b c P lam → (n₀ = 30 * (P.r + 1) ^ 2 + 6 ∧ (∀ i ∈ Finset.Icc 1 P.k, P.u i = P.u' i) ∧ ∃ l, 1 ≤ l ∧ l < P.k ∧ 2 * (n₀ : ℝ) + 1 ≤ P.u' l - P.u' (l + 1)) → 3 * (P.r + 1) ≤ 2 * p₀ → (p₀ : ℝ) ≤ C₀ * ((P.r : ℝ) + 1) ^ 2 → EigDec f A₀ lam' → Cc * ((P.r : ℝ) + 1) ^ 4 * (((3 * (P.r + 1) : ℕ) : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤ A₀ - (((2 * P.r + 2) * p₀ + n₀ * (P.r + 1) : ℕ) : ℝ) → (∀ s, |lam' s - lam s| + (((2 * P.r + 2) * p₀ + n₀ * (P.r + 1) : ℕ) : ℝ) ≤ c - 1) → TBB.RegularityBoundBigCell p f b C₃ (2 * p₀ + n₀) → TBB.ThmBpAt p f b C₄ n₀ p₀ := by
  intro hX hP hNF C C₃ C₀ hC hC₃ hC₀
  obtain ⟨c₃, Cb, -, hS⟩ := GlobalTheory.T.wignerShiftedPlacesExist_proof
  obtain ⟨C₄, Cc, hT⟩ := GlobalTheory.T.capelli_eigenfunction_bound_three_places hX hP hNF Cb C₃ (7 + C) C₀ hC₃ (by linarith) hC₀
  refine ⟨C₄, max (max Cc c₃) 0, ?_⟩
  intro P Wp Wq _ _ _ _ _ _ p f b c A₀ n₀ p₀ lam lam' hstd hcase hp₀ hp₀' heig hA hlam hreg
  obtain ⟨hn₀, he, l, hl1, hl2, hg⟩ := hcase
  obtain ⟨hG, -⟩ := hstd
  obtain ⟨hf1, hf2, hf3⟩ := heig
  have hml : l ∈ Finset.Icc 1 P.k := Finset.mem_Icc.2 ⟨hl1, hl2.le⟩
  have hml' : l + 1 ∈ Finset.Icc 1 P.k := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have Gl := hG l hml
  have Gl' := hG (l + 1) hml'
  have hc1 : 1 ≤ c := Gl.1
  have hcb : c + 2 ≤ b := Gl.2.1
  have hul : |P.u' l| ≤ b := Gl.2.2.2.2.1
  have hul' : |P.u' (l + 1)| ≤ b := Gl'.2.2.2.2.1
  have hn : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  rw [abs_le] at hul hul'
  have hnb : (n₀ : ℝ) ≤ b := by linarith [hul.2, hul'.1]
  obtain ⟨Wqp, i1, i2, i3, Wqm, j1, j2, j3, pp, pm, Ap, Am, ApPt, AmPt, a1, b1, a2, a3, -, b2, b3, -, a8, b8,
      c1, c2, -, c4⟩ := hS P Wp Wq p l n₀ (l + 1) l b he hl1 hl2 hg (fun i hi => (hG i hi).2.2.2.2.1) hnb
    (by linarith) (by omega) (by omega) hl1 hl2.le
  have hr : (0 : ℝ) ≤ P.r := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ P.k := Nat.cast_nonneg _
  have hdec := decay_le P.r P.k ((3 * (P.r + 1) : ℕ) : ℝ) hr hk (Nat.cast_nonneg _)
  have hM0 : 0 ≤ max (max Cc c₃) 0 := le_max_right _ _
  have hM1 : Cc ≤ max (max Cc c₃) 0 := (le_max_left _ _).trans (le_max_left _ _)
  have hM2 : c₃ ≤ max (max Cc c₃) 0 := (le_max_right _ _).trans (le_max_left _ _)
  set M := max (max Cc c₃) 0 with hM
  rw [mul_assoc] at hA
  have hA1 : c₃ * ((P.r : ℝ) + 1) ^ 2 * ((P.r : ℝ) * ((2 * P.r + P.k + 1 : ℕ) : ℝ) + 1) ≤ A₀ := by
    have e : ((2 * P.r + P.k + 1 : ℕ) : ℝ) = 2 * (P.r : ℝ) + P.k + 1 := by push_cast; ring
    rw [e, mul_assoc]
    have t1 := mul_le_mul_of_nonneg_right hM2
      (show 0 ≤ ((P.r : ℝ) + 1) ^ 2 * ((P.r : ℝ) * (2 * (P.r : ℝ) + P.k + 1) + 1) by positivity)
    have t2 := mul_le_mul_of_nonneg_left hdec hM0
    have t3 : (0 : ℝ) ≤ (((2 * P.r + 2) * p₀ + n₀ * (P.r + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hA2 : Cc * ((P.r : ℝ) + 1) ^ 4 * (((3 * (P.r + 1) : ℕ) : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 +
      (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤ A₀ - (((2 * P.r + 2) * p₀ : ℕ) : ℝ) - ((n₀ * (P.r + 1) : ℕ) : ℝ) := by
    rw [mul_assoc]
    have t1 := mul_le_mul_of_nonneg_right hM1
      (show 0 ≤ ((P.r : ℝ) + 1) ^ 4 * (((3 * (P.r + 1) : ℕ) : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 +
      (2 * (P.r : ℝ) + P.k + 1) ^ 3) by positivity)
    rw [Nat.cast_add ((2 * P.r + 2) * p₀)] at hA
    linarith
  have Gp := gridNum_update Gl' (P.u' (l + 1) + (n₀ : ℝ)) (abs_le.2 ⟨by linarith [hul'.1], by linarith [hul.2]⟩)
  have Gm := gridNum_update Gl (P.u' l - (n₀ : ℝ)) (abs_le.2 ⟨by linarith [hul'.1], by linarith [hul.2]⟩)
  obtain ⟨hpos, hΛ, Yp, hWp, hLp⟩ := GlobalTheory.T.grids_at_place_longCut_normaliserPositive C b c _ Wp Wqp pp lam hC (by rw [a1]; exact Gp) (by
    rw [a1]
    change ((30 * (P.r + 1) ^ 2 + 6 : ℕ) : ℝ) ≤
      |P.u (l + 1) - Function.update P.u' (l + 1) (P.u' (l + 1) + (n₀ : ℝ)) (l + 1)|
    rw [Function.update_self, he _ hml', ← hn₀]
    exact le_abs.2 (Or.inr (by linarith)))
  obtain ⟨-, -, Ym, hWm, hLm⟩ := GlobalTheory.T.grids_at_place_longCut_normaliserPositive C b c _ Wp Wqm pm lam hC (by rw [b1]; exact Gm) (by
    rw [b1]
    change ((30 * (P.r + 1) ^ 2 + 6 : ℕ) : ℝ) ≤ |P.u l - Function.update P.u' l (P.u' l - (n₀ : ℝ)) l|
    rw [Function.update_self, he _ hml, ← hn₀]
    exact le_abs.2 (Or.inl (by linarith)))
  have hgap : ∀ s t, s ≠ t → 2 * c ≤ |lam s - lam t| := by
    intro s t hst
    rcases lt_or_gt_of_ne hst with h | h
    · exact le_abs.2 (Or.inl (by linarith [Gl.2.2.2.2.2.2.1 s t h]))
    · exact le_abs.2 (Or.inr (by linarith [Gl.2.2.2.2.2.2.1 t s h]))
  exact hT P Wp Wq Wqp Wqm _ _ _ _ p pp pm f Ap Am ApPt AmPt b (b ^ ((7 + C) * ((2 * P.r + 2 : ℕ) : ℝ))) A₀ n₀ p₀
    (n₀ * (P.r + 1)) (Pst lam c) (Pst lam c) Yp Ym 3 (3 * (P.r + 1)) (by linarith) hΛ le_rfl hn₀.le hp₀' a2 a3 b2 b3
    le_rfl (by omega) hpos hpos a8 b8 hf1 hf2 c1 c2 hA2 (c4 A₀ f hA1 (hf2 1)) hreg hWp hLp hWm hLm hp₀ lam lam' c
    hf3 hgap hlam (fun _ => le_rfl) (fun _ => le_rfl)
end GlobalTheory.capelliEigenfunction_pointwiseBound_of_equalTypes
