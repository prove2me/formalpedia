-- Prove2me | solution 1 for GlobalTheory.T.thetaMatrixCoeff_rapid_decay_real_functional
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:15:00.990327+00:00
-- url     : https://prove2.me/submissions/3e83b370-58cc-4131-b5e8-a634611d5db4

import Mathlib
import Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffRapidDecayRealFunctional
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_6e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffRapidDecayRealFunctionalStatement
import Theorems.hex_ae.hex_2b.Thm_GlobalTheory_OrientedFormLaws_symplOH_laws
import Theorems.hex_44.hex_92.Thm_GlobalTheory_Size_integrableOn_mul_conj
import Theorems.hex_09.hex_cd.Thm_GlobalTheory_ThetaDecay_norm_coef_bdd
import Theorems.hex_df.hex_c5.Thm_GlobalTheory_ThetaDecay_pow_bound
import Theorems.hex_67.hex_0c.Thm_GlobalTheory_ThetaDecay_psi_symplOH_lineAt
import Theorems.hex_72.hex_e6.Thm_GlobalTheory_ThetaSquare_symplOH_zero_right
import Theorems.hex_ae.hex_87.Thm_GlobalTheory_ThetaSquare_thetaFunctions_squareIntegrable_heisenbergUnitary
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.ThetaDecay
variable {D : D7}
theorem dRho_heisO {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {θ : InfFam D} (hθ : IsInfFam θ)
    {V W : HSp D} (τ : D.what₂.Tau) (z : Matrix (Fin W.rank) (Fin V.rank) ℂ) (ξ : WO V W) {H : WO V W → ℂ}
    (hH : IsThetaFunO ψ V W H) :
    dRho (heisO ψ V W) θ τ z (heisO ψ V W ξ H) =
      heisO ψ V W ξ (dRho (heisO ψ V W) θ τ z H) +
        (-(2 * Real.pi * Complex.I) * (symplAt V W τ z (compAt θ τ ξ) : ℂ)) • heisO ψ V W ξ H := by
  have hA := (GlobalTheory.ThetaSquare.thetaFunctions_squareIntegrable_heisenbergUnitary D V W).2 ψ hψ
  have hU := hA.2.1
  have hDS := ((hA.2.2 θ hθ).1 τ z).1 H hH
  obtain ⟨l1, l2, l3, -, -⟩ := GlobalTheory.OrientedFormLaws.symplOH_laws D V W
  have skew : ∀ x y, symplOH V W y x = -symplOH V W x y := fun x y => by
    have e := l3 (x + y)
    rw [l1, l2, l2, l3 x, l3 y] at e
    linear_combination e
  set a := symplAt V W τ z (compAt θ τ ξ) with ha
  set c : ℂ := -(2 * Real.pi * Complex.I) * (a : ℂ) with hc
  funext x
  let g : ℝ → ℂ := fun t => heisO ψ V W ξ (heisO ψ V W (lineAt θ τ z t) H) x
  have hfun : (fun t : ℝ => heisO ψ V W (lineAt θ τ z t) (heisO ψ V W ξ H) x) =
      fun t : ℝ => Complex.exp (c * (t : ℂ)) * g t := by
    funext t
    simp only [g]
    rw [hU.1 (lineAt θ τ z t) ξ H, hU.1 ξ (lineAt θ τ z t) H, add_comm (lineAt θ τ z t) ξ, skew ξ,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, AddChar.map_neg_eq_inv,
      psi_symplOH_lineAt hψ hθ V W ξ τ z t, ← Complex.exp_neg, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [hc]
    push_cast
    ring
  have hg : HasDerivAt g (ψ (symplOH V W x ξ) * dRho (heisO ψ V W) θ τ z H (x + ξ)) 0 :=
    (hDS (x + ξ)).const_mul _
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (c * t)) (Complex.exp (c * ((0 : ℝ) : ℂ)) * (c * 1)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul c).cexp
  have hg0 : g 0 = heisO ψ V W ξ H x := by
    simp only [g, map_zero]
    unfold heisO
    rw [GlobalTheory.ThetaSquare.symplOH_zero_right, AddChar.map_zero_eq_one, one_mul, add_zero]
  show deriv (fun t : ℝ => heisO ψ V W (lineAt θ τ z t) (heisO ψ V W ξ H) x) 0 = _
  rw [hfun]
  refine (hexp.mul hg).deriv.trans ?_
  rw [hg0]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  show _ = ψ (symplOH V W x ξ) * dRho (heisO ψ V W) θ τ z H (x + ξ) + _
  ring
end GlobalTheory.ThetaDecay
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.ThetaDecay
variable {D : D7}
theorem norm_coef_le {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {θ : InfFam D} (hθ : IsInfFam θ)
    {V W : HSp D} {ν : Measure (WO V W)} {𝓕 : Set (WO V W)} (hν : ν.IsAddHaarMeasure)
    (h𝓕 : IsAddFundamentalDomain (ratL W V) 𝓕 ν) (τ : D.what₂.Tau) (z : Matrix (Fin W.rank) (Fin V.rank) ℂ)
    (ξ : WO V W) {G G' : WO V W → ℂ} (hG : IsThetaFunO ψ V W G) (hG' : IsThetaFunO ψ V W G') :
    |symplAt V W τ z (compAt θ τ ξ)| * ‖∫ x in 𝓕, heisO ψ V W ξ G x * star (G' x) ∂ν‖ ≤
      ‖∫ x in 𝓕, heisO ψ V W ξ G x * star (dRho (heisO ψ V W) θ τ z G' x) ∂ν‖ +
        ‖∫ x in 𝓕, heisO ψ V W ξ (dRho (heisO ψ V W) θ τ z G) x * star (G' x) ∂ν‖ := by
  have hA := (GlobalTheory.ThetaSquare.thetaFunctions_squareIntegrable_heisenbergUnitary D V W).2 ψ hψ
  have hU := hA.2.1
  have hDS := (hA.2.2 θ hθ).1 τ z
  have hDG := hDS.2.1 G hG
  have e := hDS.2.2 ν 𝓕 hν h𝓕 (heisO ψ V W ξ G) G' (hU.2.2.1 ξ G hG) hG'
  rw [dRho_heisO hψ hθ τ z ξ hG] at e
  set a := symplAt V W τ z (compAt θ τ ξ) with ha
  set c : ℂ := -(2 * Real.pi * Complex.I) * (a : ℂ) with hc
  have hI1 := GlobalTheory.Size.integrableOn_mul_conj hψ hν h𝓕 (hU.2.2.1 ξ _ hDG) hG'
  have hI2 := GlobalTheory.Size.integrableOn_mul_conj hψ hν h𝓕 (hU.2.2.1 ξ _ hG) hG'
  have hsplit : GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ (dRho (heisO ψ V W) θ τ z G) + c • heisO ψ V W ξ G) G' =
      GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ (dRho (heisO ψ V W) θ τ z G)) G' + c * GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) G' := by
    unfold GlobalTheory.Ker.ipO
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
    rw [integral_add hI1 (hI2.const_mul c), integral_const_mul]
  rw [hsplit] at e
  have e2 : c * GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) G' =
      -GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) (dRho (heisO ψ V W) θ τ z G') -
        GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ (dRho (heisO ψ V W) θ τ z G)) G' := by
    linear_combination e
  have hn : ‖c‖ = 2 * Real.pi * |a| := by
    rw [hc, norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring
  have h3 : ‖c‖ * ‖GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) G'‖ ≤
      ‖GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) (dRho (heisO ψ V W) θ τ z G')‖ +
        ‖GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ (dRho (heisO ψ V W) θ τ z G)) G'‖ := by
    rw [← norm_mul, e2, sub_eq_add_neg, ← neg_add]
    rw [norm_neg]
    exact norm_add_le _ _
  have h4 : |a| * ‖GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) G'‖ ≤ ‖c‖ * ‖GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) G'‖ := by
    rw [hn]
    have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h0 : 0 ≤ |a| * ‖GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) G'‖ := by positivity
    nlinarith
  exact h4.trans h3
end GlobalTheory.ThetaDecay
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.ThetaDecay
variable {D : D7}
theorem coef_decay : ∀ (D : D7) (V W : HSp D) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (ν : Measure (WO V W)) (𝓕 : Set (WO V W)), ν.IsAddHaarMeasure → IsAddFundamentalDomain (ratL W V) 𝓕 ν → ∀ G G' : WO V W → ℂ, IsThetaFunO ψ V W G → IsThetaFunO ψ V W G' → ∀ θ : InfFam D, IsInfFam θ → ∀ (τ : D.what₂.Tau) (z : Matrix (Fin W.rank) (Fin V.rank) ℂ) (m : ℕ), ∃ C : ℝ, ∀ ξ : WO V W, |GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars.symplAt V W τ z (compAt θ τ ξ)| ^ m * ‖∫ x in 𝓕, heisO ψ V W ξ G x * star (G' x) ∂ν‖ ≤ C := by
  intro D V W ψ hψ ν 𝓕 hν h𝓕 G G' hG hG' θ hθ τ z m
  have hDS := (((GlobalTheory.ThetaSquare.thetaFunctions_squareIntegrable_heisenbergUnitary D V W).2 ψ hψ).2.2 θ hθ).1 τ z
  exact pow_bound (IsThetaFunO ψ V W) (dRho (heisO ψ V W) θ τ z)
    (fun ξ F F' => ∫ x in 𝓕, heisO ψ V W ξ F x * star (F' x) ∂ν) (fun ξ => symplAt V W τ z (compAt θ τ ξ))
    (fun F hF => hDS.2.1 F hF) (fun F F' hF hF' => norm_coef_bdd hψ hν h𝓕 hF hF')
    (fun ξ F F' hF hF' => norm_coef_le hψ hθ hν h𝓕 τ z ξ hF hF') m G G' hG hG'
end GlobalTheory.ThetaDecay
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V W : HSp D) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (ν : Measure (WO V W)) (𝓕 : Set (WO V W)), ν.IsAddHaarMeasure → IsAddFundamentalDomain (ratL W V) 𝓕 ν → ∀ G G' : WO V W → ℂ, IsThetaFunO ψ V W G → IsThetaFunO ψ V W G' → ∀ θ : InfFam D, IsInfFam θ → ∀ (τ : D.what₂.Tau) (z : Matrix (Fin W.rank) (Fin V.rank) ℂ) (m : ℕ), ∃ C : ℝ, ∀ ξ : WO V W, |GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars.symplAt V W τ z (compAt θ τ ξ)| ^ m * ‖∫ x in 𝓕, heisO ψ V W ξ G x * star (G' x) ∂ν‖ ≤ C := by
  first | exact @GlobalTheory.ThetaDecay.coef_decay | exact GlobalTheory.ThetaDecay.coef_decay | (intros; apply GlobalTheory.ThetaDecay.coef_decay <;> assumption)
