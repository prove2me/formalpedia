-- Prove2me | solution 1 for GlobalTheory.T.hasDerivAt_thetaSum_heisenbergLine
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:23:46.751284+00:00
-- url     : https://prove2.me/submissions/09c46ae3-c5e5-4120-baf9-2ebc0db7e676

import Mathlib
import Definitions.hex_1a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumHeisenbergLine
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumHeisenbergLineStatement
import Theorems.hex_57.hex_60.Thm_GlobalTheory_HeisLineTheta_e_smul
import Theorems.hex_51.hex_8e.Thm_GlobalTheory_HeisLineTheta_evI_add_realAd_mul
import Theorems.hex_63.hex_95.Thm_GlobalTheory_HeisLineTheta_hasDerivAt_line
import Theorems.hex_52.hex_e8.Thm_GlobalTheory_HeisLineTheta_majorant
import Theorems.hex_ef.hex_b6.Thm_GlobalTheory_HeisLineTheta_norm_rho
import Theorems.hex_2a.hex_19.Thm_GlobalTheory_HeisLineTheta_rho_zero
import Theorems.hex_bb.hex_58.Thm_GlobalTheory_HeisLineTheta_snd_add_realAd_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory.HeisLineTheta
theorem GlobalTheory.HeisLineTheta.hasDerivAt_thetaSum_line : ∀ {F : Type} [Field F] [NumberField F] {W : Type} [AddCommGroup W] [Module (AF F) W] {B : W → W → AF F}
    {κ : Type} [Fintype κ] (d : GlobalTheory.WeilM.Darboux B κ) (ψ : AddChar (AF F) ℂ), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsStd ψ →
    ∀ u : W, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F) u →
    ∀ Φ ∈ GlobalTheory.WeilM.schA F κ, ∀ Φ' ∈ GlobalTheory.WeilM.schA F κ,
      (∀ x, HasDerivAt (fun t : ℝ => d.rho ψ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.realAd F t • u) Φ x) (Φ' x) 0) →
      ∀ u' : W, HasDerivAt (fun t : ℝ => GlobalTheory.WeilM.thetaSum F (d.rho ψ u' (d.rho ψ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.realAd F t • u) Φ)))
        (GlobalTheory.WeilM.thetaSum F (d.rho ψ u' Φ')) 0 := by
  intro F _ _ W _ _ B κ _ d ψ hψ u hu Φ hΦ Φ' hΦ' hd u'
  classical
  set a' := (d.e u').1 with ha'
  set a := (d.e u).1 with ha
  set y : ℝ → κ → AF F := fun t i => a' i + GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.realAd F t * a i with hy
  have hyf : ∀ t i, Prod.snd (y t i) = Prod.snd (a' i) := fun t i => snd_add_realAd_mul t _ _
  set R := ‖fun i => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F (a' i)‖ + ‖fun i => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F (a i)‖ with hR
  have hyR : ∀ t : ℝ, |t| ≤ 1 → ‖fun i => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F (y t i)‖ ≤ R := by
    intro t ht
    have e : (fun i => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F (y t i)) =
        (fun i => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F (a' i)) + t • (fun i => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F (a i)) := by
      funext i
      simp only [hy, evI_add_realAd_mul, Pi.add_apply, Pi.smul_apply]
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  have hval : ∀ (Ψ : (κ → AF F) → ℂ) (ξ : κ → F) (t : ℝ),
      ‖d.rho ψ u' (d.rho ψ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.realAd F t • u) Ψ) (fun i => algebraMap F (AF F) (ξ i))‖ =
        ‖Ψ ((fun i => algebraMap F (AF F) (ξ i)) + y t)‖ := by
    intro Ψ ξ t
    rw [norm_rho hψ, norm_rho hψ, e_smul]
    congr 2
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy, add_assoc]
    rfl
  obtain ⟨c, hc, hcb⟩ := majorant hΦ' (fun i => Prod.snd (a' i)) R
  obtain ⟨c0, hc0, hcb0⟩ := majorant hΦ (fun i => Prod.snd (a' i)) R
  have hmem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set G : (κ → F) → ℝ → ℂ := fun ξ s =>
    d.rho ψ u' (d.rho ψ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.realAd F s • u) Φ) (fun i => algebraMap F (AF F) (ξ i)) with hG
  set G' : (κ → F) → ℝ → ℂ := fun ξ s =>
    d.rho ψ u' (d.rho ψ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.realAd F s • u) Φ') (fun i => algebraMap F (AF F) (ξ i)) with hG'
  have hv : GlobalTheory.WeilM.thetaSum F (d.rho ψ u' Φ') = ∑' ξ : κ → F, G' ξ 0 := by
    simp only [hG', rho_zero]
    rfl
  rw [hv]
  show HasDerivAt (fun t : ℝ => ∑' ξ : κ → F, G ξ t) (∑' ξ : κ → F, G' ξ 0) 0
  refine hasDerivAt_tsum_of_isPreconnected (g := G) (g' := G') hc isOpen_Ioo isPreconnected_Ioo
    (fun ξ t _ => ?_) (fun ξ t ht => ?_) hmem ?_ hmem
  · exact (hasDerivAt_line d ψ u hd _ t).const_mul _
  · rw [hG', hval]
    exact hcb ξ (y t) (hyf t) (hyR t (abs_le.2 ⟨ht.1.le, ht.2.le⟩))
  · refine Summable.of_norm_bounded hc0 fun ξ => ?_
    rw [hG, hval]
    exact hcb0 ξ (y 0) (hyf 0) (hyR 0 (by simp))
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
set_option maxHeartbeats 1000000
theorem solution : ∀ {F : Type} [Field F] [NumberField F] {W : Type} [AddCommGroup W] [Module (AF F) W] {B : W → W → AF F}
    {κ : Type} [Fintype κ] (d : GlobalTheory.WeilM.Darboux B κ) (ψ : AddChar (AF F) ℂ), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsStd ψ →
    ∀ u : W, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F) u →
    ∀ Φ ∈ GlobalTheory.WeilM.schA F κ, ∀ Φ' ∈ GlobalTheory.WeilM.schA F κ,
      (∀ x, HasDerivAt (fun t : ℝ => d.rho ψ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.realAd F t • u) Φ x) (Φ' x) 0) →
      ∀ u' : W, HasDerivAt (fun t : ℝ => GlobalTheory.WeilM.thetaSum F (d.rho ψ u' (d.rho ψ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.realAd F t • u) Φ)))
        (GlobalTheory.WeilM.thetaSum F (d.rho ψ u' Φ')) 0 := by
  first | exact @GlobalTheory.HeisLineTheta.hasDerivAt_thetaSum_line | exact GlobalTheory.HeisLineTheta.hasDerivAt_thetaSum_line | (intros; apply GlobalTheory.HeisLineTheta.hasDerivAt_thetaSum_line <;> assumption)
