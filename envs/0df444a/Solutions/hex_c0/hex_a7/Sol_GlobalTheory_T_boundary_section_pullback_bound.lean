-- Prove2me | solution 1 for GlobalTheory.T.boundary_section_pullback_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:23:58.772281+00:00
-- url     : https://prove2.me/submissions/1c3108e1-a1d0-4ef5-b5cb-26616d9aded9

import Mathlib
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBound
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_c8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBoundStatement
import Theorems.hex_e4.hex_4d.Thm_GlobalTheory_FubiniStudyPot_exists_posPot
import Theorems.hex_10.hex_1e.Thm_GlobalTheory_LogResCurv_continuous_of_smooth
import Theorems.hex_82.hex_ff.Thm_GlobalTheory_LogResCurv_listForm_add
import Theorems.hex_52.hex_24.Thm_GlobalTheory_LogResCurv_listForm_self
import Theorems.hex_39.hex_e7.Thm_GlobalTheory_LogResCurv_logNormSec_nonpos
import Theorems.hex_22.hex_ea.Thm_GlobalTheory_LogResCurv_mInt_lower_of_tail
import Theorems.hex_9f.hex_9b.Thm_GlobalTheory_LogResCurv_mInt_nonpos_off
import Theorems.hex_5a.hex_02.Thm_GlobalTheory_LogResCurv_psh_mono
import Theorems.hex_60.hex_17.Thm_GlobalTheory_LogResCurv_pullback_add_ofFun
import Theorems.hex_cb.hex_e8.Thm_GlobalTheory_LogResCurv_smooth_comp_holo
import Theorems.hex_7d.hex_ba.Thm_GlobalTheory_LogResCurv_sum_log_le
import Theorems.hex_a7.hex_67.Thm_GlobalTheory_Mean4O_LogTail_tail
import Theorems.hex_22.hex_69.Thm_GlobalTheory_PshPull_isPsh_pullback
import Theorems.hex_86.hex_75.Thm_GlobalTheory_isBd_pullback_boundary
import Theorems.hex_ec.hex_7c.Thm_GlobalTheory_isSection_pullback_holoMap
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6d.hex_59.Thm_ReciprocityTheory_AnForm_M_mIntAdd
import Theorems.hex_6c.hex_c9.Thm_ReciprocityTheory_AnForm_M_mIntRsmul
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_d5.hex_b2.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_interior_bdry_eq_empty
import Theorems.hex_35.hex_3d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_exists_psh_chern_bound
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot
import Theorems.hex_17.hex_c2.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_mInt_congr_phi
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open ReciprocityTheory.AnForm.P GlobalTheory.Mean4O
open scoped ENNReal
namespace GlobalTheory.LogResCurv
theorem curvature_term_bounded : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s → (∀ y, normSec L s y ≤ 1) →
    ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas (n + 1) Y),
    IsProjective B → ∀ (μ : Y → X) (hμ : HoloMap B A μ) (r : ℕ) (W : Fin r → Set Y)
    (e : Fin (m + 1) → Fin r → ℕ),
    IsJointSNC B μ (Fin.cons L Λ) (Fin.cons s σ) W e →
    ∀ (w : ℕ → X → ℝ) (K : ℝ), (∀ R, A.Smooth (w R)) → (∀ R, IsPsh A (α + LocPot.ofFun (w R))) →
    (∀ R x, x ∉ boundary σ →
        -(K * (1 + ∑ i, Real.log (rFun (Λ i) (σ i) x))) ≤ w R x ∧ w R x ≤ 0) →
    ∃ C : ℝ, ∀ (R : ℕ) (T : Fin n → LocPot Y), (∀ k, T k = (α + LocPot.ofFun (w R)).pullback μ hμ.1 ∨ T k = α.pullback μ hμ.1) →
      mInt B (Fin.cons (L.pullback μ hμ.1) T) (fun y => w R (μ y)) ≤ C := by
  intro d X _ _ _ A m α Λ σ c hS L s hL _ _ n Y _ _ _ B hB μ hμ r W e hJ w K hw hwp hwb
  obtain ⟨hα, hαp, hσ, -⟩ := hS
  obtain ⟨Om, hO, hOpos⟩ := GlobalTheory.FubiniStudyPot.exists_posPot (n + 1) Y B hB
  have hOp := TailBoundAlt.isPsh_of_isPosPot B Om hOpos
  have hint : ∀ i, interior {y | σ i (μ y) (μ y) = 0} = ∅ := fun i => by
    have hsec := GlobalTheory.isSection_pullback_holoMap d (n + 1) X Y A B μ hμ (Λ i) (σ i) (hσ i).2.1
    refine LeviFormBoundaryTopology.interior_bdry_eq_empty (m := e i.succ) (W := W) hsec fun y => ?_
    obtain ⟨χ, h1, h2, κ, h3, h4, h5⟩ := hJ y
    obtain ⟨h6, u, h7, h8, h9⟩ := h5 i.succ
    exact ⟨χ, h1, h2, h6, κ, h3, h4, u, h7, h8, h9⟩
  have hBd := GlobalTheory.isBd_pullback_boundary d X A m Λ σ (fun i => ⟨(hσ i).1, (hσ i).2.1, (hσ i).2.2.2⟩) (n + 1) Y B μ hμ hint
    Om hO hOpos
  set Z := μ ⁻¹' boundary σ with hZ
  set ρ : Y → ℝ := fun y => Real.exp 1 - 2 * ∑ i, logNormSec (Λ i) (σ i) (μ y) with hρ
  have hL' := isPotentialPullback A B μ hμ L hL
  have hα' := isPotentialPullback A B μ hμ α hα
  have hαp' := GlobalTheory.PshPull.isPsh_pullback d X A (n + 1) Y B μ hμ α hα (TailBoundAlt.isPsh_of_isPosPot A α hαp)
  obtain ⟨K₁, hK₁, hLp, -⟩ := TailBoundAlt.exists_psh_chern_bound B Om _ hO hOpos hL'
  obtain ⟨K₂, hK₂, ha1, ha2⟩ := TailBoundAlt.exists_psh_chern_bound B Om _ hO hOpos hα'
  obtain ⟨K₃, hK₃, ho1, ho2⟩ := TailBoundAlt.exists_psh_chern_bound B Om _ hO hOpos hO
  have hKm : 0 ≤ max K 0 * (1 + (m : ℝ)) := by positivity
  set K' := K₂ + K₃ + max K 0 * (1 + (m : ℝ)) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hρe := hBd.2.2.2.2.2.1
  obtain ⟨C, hC⟩ := GlobalTheory.Mean4O.LogTail.tail (n + 1) Y B Z ρ Om hBd K'
  have ha1' := psh_mono B hO hOp hα' ha1 (C' := K') (by linarith)
  have ha2' := psh_mono B hO hOp (isPotentialRsmul B _ _ hα') ha2 (C' := K') (by linarith)
  have hlO : ListForm B Z ρ Om K' Om := listForm_self B hK'0 hρe hO (psh_mono B hO hOp hO ho1 (by linarith))
    (psh_mono B hO hOp (isPotentialRsmul B _ _ hO) ho2 (by linarith)) hOp
  refine ⟨K₁ * (K' * (C * Real.log (Real.exp 1) ^ (n + 1 + 1) / Real.exp 1)), fun R T hT => ?_⟩
  have hg := smooth_comp_holo A B μ hμ _ (hw R)
  have hgc := continuous_of_smooth B hg
  have hgb : ∀ y, y ∉ Z → -(K' * Real.log (ρ y)) ≤ w R (μ y) ∧ w R (μ y) ≤ 0 := fun y hy => by
    obtain ⟨h1, h2⟩ := hwb R (μ y) hy
    refine ⟨le_trans ?_ h1, h2⟩
    obtain ⟨h3, h4⟩ := sum_log_le (fun i => logNormSec (Λ i) (σ i) (μ y))
      fun i => logNormSec_nonpos ((hσ i).2.2.2 _)
    have h5 : 0 ≤ Real.log (ρ y) := Real.log_nonneg ((Real.one_le_exp zero_le_one).trans (hρe y hy))
    have h6 := mul_le_mul (le_max_left K 0) h4 h3 (le_max_right K 0)
    have h7 := mul_nonneg (add_nonneg hK₂ hK₃) h5
    have h8 : K' * Real.log (ρ y) =
        (K₂ + K₃) * Real.log (ρ y) + max K 0 * ((1 + (m : ℝ)) * Real.log (ρ y)) := by rw [hK']; ring
    rw [h8]
    exact neg_le_neg (h6.trans (le_add_of_nonneg_left h7))
  have hwR := isPotentialAdd A _ _ hα (isPotential_ofFun A _ (hw R))
  have hTall : ∀ k, IsPotential B (T k) ∧ IsPsh B (T k) ∧ ListForm B Z ρ Om K' (T k) := fun k => by
    rcases hT k with h | h <;> rw [h]
    · have hp := GlobalTheory.PshPull.isPsh_pullback d X A (n + 1) Y B μ hμ _ hwR (hwp R)
      refine ⟨isPotentialPullback A B μ hμ _ hwR, hp, ?_⟩
      rw [pullback_add_ofFun] at hp ⊢
      exact listForm_add B hα' ha1' ha2' hg hgb hp
    · exact ⟨hα', hαp', listForm_self B hK'0 hρe hα' ha1' ha2' hαp'⟩
  have hTp : ∀ k, IsPotential B (T k) := fun k => (hTall k).1
  have hP := isPotentialAdd B _ _ (isPotentialRsmul B K₁ Om hO) hL'
  have hQ := isPotentialRsmul B (-K₁) Om hO
  have hcons : ∀ P : LocPot Y, IsPotential B P → ∀ i, IsPotential B ((Fin.cons P T : Fin (n + 1) → LocPot Y) i) :=
    fun P hP i => Fin.cases hP hTp i
  have e1 : mInt B (Fin.cons (L.pullback μ hμ.1) T) (fun y => w R (μ y)) =
      mInt B (Fin.cons ((Om.rsmul K₁ + L.pullback μ hμ.1) + Om.rsmul (-K₁)) T) (fun y => w R (μ y)) := by
    refine TailBoundAlt.mInt_congr_phi B _ _ (fun i => Fin.cases ?_ (fun _ => rfl) i) _
    funext x z
    show (L.pullback μ hμ.1).φ x z = (K₁ * Om.φ x z + (L.pullback μ hμ.1).φ x z) + -K₁ * Om.φ x z
    ring
  rw [e1, mIntAdd B _ _ T hP hQ hTp _ (mIntegrableCont B _ (hcons _ hP) _ hgc)
    (mIntegrableCont B _ (hcons _ hQ) _ hgc), mIntRsmul B _ Om T hO hTp]
  have b1 := mInt_nonpos_off B (Fin.cons (Om.rsmul K₁ + L.pullback μ hμ.1) T) (hcons _ hP)
    (fun i => Fin.cases hLp (fun k => (hTall k).2.1) i) Z hBd.2.1 hgc fun y hy => (hgb y hy).2
  have b2 := mInt_lower_of_tail B hBd hK'0 hC (Fin.cons Om T) (hcons _ hO)
    (fun i => Fin.cases hOp (fun k => (hTall k).2.1) i) (fun i => Fin.cases hlO (fun k => (hTall k).2.2) i) hgc
    fun y hy => (hgb y hy).1
  have b3 := mul_le_mul_of_nonneg_left b2 hK₁
  linarith
end GlobalTheory.LogResCurv
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s → (∀ y, normSec L s y ≤ 1) →
    ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas (n + 1) Y),
    IsProjective B → ∀ (μ : Y → X) (hμ : HoloMap B A μ) (r : ℕ) (W : Fin r → Set Y)
    (e : Fin (m + 1) → Fin r → ℕ),
    IsJointSNC B μ (Fin.cons L Λ) (Fin.cons s σ) W e →
    ∀ (w : ℕ → X → ℝ) (K : ℝ), (∀ R, A.Smooth (w R)) → (∀ R, IsPsh A (α + LocPot.ofFun (w R))) →
    (∀ R x, x ∉ boundary σ →
        -(K * (1 + ∑ i, Real.log (rFun (Λ i) (σ i) x))) ≤ w R x ∧ w R x ≤ 0) →
    ∃ C : ℝ, ∀ (R : ℕ) (T : Fin n → LocPot Y), (∀ k, T k = (α + LocPot.ofFun (w R)).pullback μ hμ.1 ∨ T k = α.pullback μ hμ.1) →
      mInt B (Fin.cons (L.pullback μ hμ.1) T) (fun y => w R (μ y)) ≤ C := by
  first | exact @GlobalTheory.LogResCurv.curvature_term_bounded | exact GlobalTheory.LogResCurv.curvature_term_bounded | (intros; apply GlobalTheory.LogResCurv.curvature_term_bounded <;> assumption)
