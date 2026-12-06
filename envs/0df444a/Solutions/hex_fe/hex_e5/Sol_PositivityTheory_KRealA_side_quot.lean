-- Prove2me | solution 1 for PositivityTheory.KRealA.side_quot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:18:49.383484+00:00
-- url     : https://prove2.me/submissions/97025ddf-4ad8-4cf3-bf52-ccfd994d7a1e

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_ef.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyFinitePiTensorSumOfFactorOperators
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakExponentialActionOnFockVectors
import Definitions.hex_fc.hex_1b.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsmOne
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_1c.hex_07.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLParity
import Definitions.hex_14.hex_71.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_PolRange
import Definitions.hex_6e.hex_b9.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsm
import Theorems.hex_46.hex_fd.Thm_PositivityTheory_KRealA_exp_equiv
import Theorems.hex_6f.hex_7d.Thm_PositivityTheory_KRealA_exp_id
import Theorems.hex_b4.hex_bd.Thm_PositivityTheory_KRealA_i_actslaws
import Theorems.hex_7c.hex_bf.Thm_PositivityTheory_KRealA_i_expact
import Theorems.hex_12.hex_8a.Thm_PositivityTheory_KRealA_i_genex
import Theorems.hex_62.hex_81.Thm_PositivityTheory_KRealA_i_kline
import Theorems.hex_85.hex_57.Thm_PositivityTheory_KRealA_i_lineex
import Theorems.hex_ce.hex_9e.Thm_PositivityTheory_KRealA_i_locfin
import Theorems.hex_ba.hex_07.Thm_PositivityTheory_KRealA_isLift_fock1
import Theorems.hex_a7.hex_c5.Thm_PositivityTheory_KRealA_locFin_fock1
import Theorems.hex_47.hex_84.Thm_PositivityTheory_KRealA_map_sumPl
import Theorems.hex_5c.hex_26.Thm_PositivityTheory_KRealA_map_surj
import Theorems.hex_58.hex_af.Thm_PositivityTheory_KRealA_pol_eq
import Theorems.hex_fb.hex_ea.Thm_PositivityTheory_KRealA_sumPl_zero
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
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.KRealA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d P Q R S : ℕ} {Y : Spc F E n} {W : Spc F E d} (B : Base F E) (M : Model σ Y W) (om : Rep σ Y W)
  (N : InfinitePlace F → GKMod R S) (p : ∀ w, Formalism.BasicNotions.TH.Pol P Q R S →ₗ[ℂ] (N w).V)
  (Φ : Tens F P Q R S →ₗ[ℂ] SInf F (Fin n × Fin d)) (Ψ : SInf F (Fin n × Fin d) →ₗ[ℂ] Tens F P Q R S)
theorem solution (x t : InfinitePlace F → ℚ) (hp : ∀ w, IsLift (x w) (t w) (N w) (p w)) (c : InfinitePlace F → ℂ)
    (hxc : ∀ w, (x w : ℂ) + c w = 0) (hΨ : Ψ ∘ₗ Φ = LinearMap.id) (hrange : LinearMap.range Φ = M.Pol B.ψ B.emb)
    (hcm : IsCMExt F E σ) (A : InfinitePlace F → Matrix (Fin n) (Ix P Q) ℂ)
    (hA : ∀ w, IsFrame ((1 : ℂ) • (incM F Y.J).map (piInf (B.emb w))) (A w)) (hAθ : ∀ w, Y.θ w * A w = A w * Jm P Q)
    (hact : ActsBy B.emb A (om.comp (MonoidHom.inl _ _)) Φ (fockAct1 P Q R S) c)
    (hadm : ∀ g, ∀ l ∈ (adeleClass F).adm (Fin n × Fin d), l ∘ₗ om g ∈ (adeleClass F).adm (Fin n × Fin d)) :
    RealQuot B M om (PiTensorProduct.map p ∘ₗ Ψ) := by
  have hpΦ : ∀ T, (PiTensorProduct.map p ∘ₗ Ψ) (Φ T) = PiTensorProduct.map p T := fun T => by
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply Ψ Φ, hΨ, LinearMap.id_apply]
  have hz : PiTensorProduct.map p ∘ₗ sumPl (fun w => fockAct1 P Q R S (0 : Mat P Q) + (c w * (0 : Mat P Q).trace) • 1) = 0 := by
    simp [sumPl_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrange, ← LinearMap.range_comp, LinearMap.comp_assoc, hΨ, LinearMap.comp_id, LinearMap.range_eq_top]
    exact map_surj p fun w => (hp w).1
  · intro γ hγ f hf f₁ hf₁
    obtain ⟨T, rfl⟩ := pol_eq B M Φ hrange hf
    obtain ⟨Yg, -, hY⟩ := i_genex F E σ (Fin n) P Q B.emb (incM F Y.J) 1 A hcm hA γ hγ
    have hsd := hact γ hγ Yg hY T
    have h1 := (i_actslaws F _ (Φ T) _ f₁).1 _ (fun t => map_zero _) hsd
    have e := (i_actslaws F _ (Φ T) _ f₁).2.2.1 _ h1 hf₁
    rw [← e, hpΦ, ← LinearMap.comp_apply, map_sumPl p _ (fun _ => 0) fun w => isLift_fock1 (hp w) _ _ (hxc w), sumPl_zero]
    rfl
  · intro k hk f hf f₁ hf₁
    obtain ⟨T, rfl⟩ := pol_eq B M Φ hrange hf
    obtain ⟨γ, hγ, Yg, hgen, hKC, hγ1⟩ := i_kline i_lineex F E σ (Fin n) P Q B.emb (incM F Y.J) 1 A Y.θ hcm hA hAθ k hk.1 hk.2
    have hloc := i_locfin _ _ _ (fun w => locFin_fock1 P Q R S (Yg w) (hKC w) (c w * (Yg w).trace))
    obtain ⟨U, hU, hSA⟩ := i_expact F (Fin n × Fin d) _ Φ _ ((om.comp (MonoidHom.inl _ _)).comp γ) hloc
      (fun t l hl => hadm _ l hl) (fun T => hact γ hγ Yg hgen T)
    have h1 := (i_actslaws F _ (Φ T) (Φ (U T)) f₁).2.1 _ (map_zero _) (hSA T)
    rw [MonoidHom.comp_apply, hγ1] at h1
    have e := (i_actslaws F _ (Φ T) _ f₁).2.2.2.1 _ h1 hf₁
    rw [← e, hpΦ, hpΦ]
    have h0 : PiTensorProduct.map p ∘ₗ (0 : Module.End ℂ (Tens F P Q R S)) =
        sumPl (fun w => (0 : Module.End ℂ (N w).V)) ∘ₗ PiTensorProduct.map p := by
      rw [sumPl_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    have := exp_equiv hU exp_id (map_sumPl p _ (fun _ => 0) fun w => isLift_fock1 (hp w) _ _ (hxc w)) h0 (v := T) (v' := T) rfl
    simpa using this
