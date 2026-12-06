-- Prove2me | solution 1 for PositivityTheory.ThKEst.W.coef_split
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:17:18.628432+00:00
-- url     : https://prove2.me/submissions/53e6da22-97fd-4602-bd04-506570036941

import Mathlib
import Definitions.hex_e7.hex_a9.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ContinuousMixedSymm
import Definitions.hex_0c.hex_2a.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FinBound
import Definitions.hex_d9.hex_71.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatCpt
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_1b.hex_a6.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefBd
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_adele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_b8.hex_e8.Thm_PositivityTheory_ThKEst_W_dual_cpt
import Theorems.hex_d4.hex_d5.Thm_PositivityTheory_ThKEst_W_fin_bound
import Theorems.hex_0f.hex_08.Thm_PositivityTheory_ThKEst_W_isCharAF
import Theorems.hex_ab.hex_0e.Thm_PositivityTheory_ThKEst_W_psi_re
import Theorems.hex_03.hex_cb.Thm_PositivityTheory_ThKEst_W_pureA_spl
import Theorems.hex_51.hex_15.Thm_PositivityTheory_ThKEst_W_real_bound
import Theorems.hex_0b.hex_04.Thm_PositivityTheory_ThKEst_W_spl_cont
import Theorems.hex_16.hex_42.Thm_PositivityTheory_ThKEst_W_spl_dot
import Theorems.hex_27.hex_af.Thm_PositivityTheory_ThKEst_W_spl_symm_cont
import Theorems.hex_6b.hex_25.Thm_PositivityTheory_ThKEst_W_trace_nondeg
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK NumberField.mixedEmbedding
open GlobalTheory.EmbChart (atPlace atPlace_mul_right evFin_atPlace)
open scoped TensorProduct ENNReal NNReal Classical
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open PositivityTheory.ThKEst.W
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem solution [IsTotallyReal F] (hR : CoefReal) {ψ : AddChar (AF F) ℂ} (hstd : IsStd ψ) (μ : Measure (κ → AF F))
    (hμ : μ.IsAddHaarMeasure) {φ₁ φ₂ : (κ → Af F) → ℂ} (h₁ : φ₁ ∈ SB _) (h₂ : φ₂ ∈ SB _) (N : ℕ) :
    ∃ (p : Seminorm ℂ (SInf F κ)) (C : ℝ) (K : Set ((κ → Af F) × (κ → Af F))), Continuous p ∧ 0 ≤ C ∧ IsCompact K ∧
      ∀ (f₁ f₂ : SInf F κ) x y, ‖coef F ψ μ (pureA F f₁ φ₁) (pureA F f₂ φ₂) (spl F κ x, spl F κ y)‖ *
        (1 + ‖x.1‖ + ‖y.1‖) ^ N ≤ C * (p f₁ * p f₂) ∧
        (coef F ψ μ (pureA F f₁ φ₁) (pureA F f₂ φ₂) (spl F κ x, spl F κ y) ≠ 0 → (x.2, y.2) ∈ K) := by
  have hψ := isCharAF hstd
  haveI := GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele F
  haveI := GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele F
  haveI := GlobalTheory.AdelicUnitaryTop.secondCountable_adele F
  haveI : BorelSpace (κ → AF F) := ⟨rfl⟩
  letI : MeasurableSpace (κ → Af F) := borel _
  haveI : BorelSpace (κ → Af F) := ⟨rfl⟩
  letI : MeasurableSpace (κ → mixedSpace F) := borel _
  haveI : BorelSpace (κ → mixedSpace F) := ⟨rfl⟩
  let β : (κ → mixedSpace F) →ₗ[ℝ] (κ → mixedSpace F) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun y u => -Algebra.trace ℝ (mixedSpace F) (u ⬝ᵥ y))
      (fun _ _ _ => by rw [dotProduct_add, map_add, neg_add]) (fun _ _ _ => by rw [dotProduct_smul, map_smul, smul_neg])
      (fun _ _ _ => by rw [add_dotProduct, map_add, neg_add]) (fun _ _ _ => by rw [smul_dotProduct, map_smul, smul_neg])
  obtain ⟨ν, hν, hb⟩ := real_bound hR _ β fun y hy => trace_nondeg y fun u => by
    rw [dotProduct_comm, ← neg_eq_zero]
    exact LinearMap.congr_fun hy u
  obtain ⟨p, hp, hb⟩ := hb N
  let ν' : Measure (κ → Af F) := Measure.addHaar
  obtain ⟨C, K, hK, hC⟩ := fin_bound ν' (fun y u : κ → Af F => ψ (fi F (u ⬝ᵥ y))) (fun _ _ => hψ.2.1 _)
    (fun _ _ _ => by rw [add_dotProduct, map_add, AddChar.map_add_eq_mul]) (dual_cpt hψ) h₁ h₂
  haveI : (ν.prod ν').IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  haveI : (Measure.map (spl F κ) (ν.prod ν')).IsAddHaarMeasure :=
    (spl F κ).isAddHaarMeasure_map (ν.prod ν') spl_cont spl_symm_cont
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, μ = c • Measure.map (spl F κ) (ν.prod ν') := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  let e : ((κ → mixedSpace F) × (κ → Af F)) ≃ₜ (κ → AF F) := ⟨(spl F κ).toEquiv, spl_cont, spl_symm_cont⟩
  have key : ∀ (f₁ f₂ : SInf F κ) x y, coef F ψ μ (pureA F f₁ φ₁) (pureA F f₂ φ₂) (spl F κ x, spl F κ y) =
      c * (ψ (⅟(2 : AF F) * (spl F κ x ⬝ᵥ spl F κ y)) *
        ((∫ u, Complex.exp (2 * Real.pi * Complex.I * (β y.1 u : ℝ)) * f₁ (u + x.1) * (starRingEnd ℂ) (f₂ u) ∂ν) *
        ∫ u, ψ (fi F (u ⬝ᵥ y.2)) * φ₁ (u + x.2) * (starRingEnd ℂ) (φ₂ u) ∂ν')) := fun f₁ f₂ x y => by
    rw [coef, hc, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, ← integral_prod_mul,
      show Measure.map (spl F κ) (ν.prod ν') = Measure.map e.toMeasurableEquiv (ν.prod ν') from rfl,
      integral_map_equiv]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    show ψ (spl F κ u ⬝ᵥ spl F κ y + _) * pureA F f₁ φ₁ (spl F κ u + spl F κ x) *
      (starRingEnd ℂ) (pureA F f₂ φ₂ (spl F κ u)) = _
    rw [← map_add, pureA_spl, pureA_spl, spl_dot u y, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, psi_re hstd,
      map_mul (starRingEnd ℂ)]
    simp only [β, LinearMap.mk₂_apply, Prod.fst_add, Prod.snd_add, Complex.ofReal_neg, mul_neg, neg_mul]
    ring
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0).1
  refine ⟨p, c * C, K, hp, by positivity, hK, fun f₁ f₂ x y => ⟨?_, fun h => (hC x.2 y.2).2 fun h0 => h ?_⟩⟩
  · rw [key, norm_mul, norm_mul, norm_mul, hψ.2.1, one_mul, Complex.norm_real, NNReal.norm_eq]
    have a := hb f₁ f₂ x.1 y.1
    have b := (hC x.2 y.2).1
    have gen : ∀ A B D Q : ℝ, 0 ≤ A * D → A * D ≤ Q → B ≤ C → c * (A * B) * D ≤ c * C * Q := fun A B D Q h0 h1 h2 => by
      calc c * (A * B) * D = c * (B * (A * D)) := by ring
        _ ≤ c * (C * Q) := mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 h0 hC0) c.coe_nonneg
        _ = _ := (mul_assoc _ _ _).symm
    exact gen _ _ _ _ (by positivity) a b
  · rw [key, h0, mul_zero, mul_zero, mul_zero]
