-- Prove2me | solution 1 for GlobalTheory.SmoothForms.Reduce.reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:25:31.206383+00:00
-- url     : https://prove2.me/submissions/a48ce476-bb8c-4860-8fb2-88d7e1239178

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_2c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBound
import Theorems.hex_6d.hex_f7.Thm_GlobalTheory_SmoothForms_Reduce_exists_small_frame
import Theorems.hex_0e.hex_f0.Thm_GlobalTheory_SmoothForms_Reduce_exists_unitary_to_finite
import Theorems.hex_83.hex_51.Thm_GlobalTheory_SmoothForms_Reduce_bddDen_of_frame
import Theorems.hex_c6.hex_1d.Thm_GlobalTheory_SmoothForms_Reduce_exists_int_bounds
import Theorems.hex_52.hex_b5.Thm_GlobalTheory_SmoothForms_Reduce_normInf_le
import Theorems.hex_90.hex_12.Thm_GlobalTheory_SmoothForms_Reduce_isRat_of_unitary
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_73.hex_95.Thm_Formalism_L2_Pj_AA_ne_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f2.hex_66.Thm_GlobalTheory_Member_LatSelfDual_AAbar_ne_zero
import Theorems.hex_90.hex_09.Thm_GlobalTheory_Member_LatSelfDual_frameForm_smul_left
import Theorems.hex_95.hex_c4.Thm_GlobalTheory_Member_LatSelfDual_selfDual
import Theorems.hex_9b.hex_19.Thm_GlobalTheory_Member_latG_lattice_and_completion
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_Member_latHat_eq_hat_and_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.SmoothForms GlobalTheory.SmoothForms.Reduce
variable {D : D7}
namespace GlobalTheory.SmoothForms.Reduce
theorem _root_.solution : ∀ (D : D7) (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D),
    IsInfFam θ → OrthoSmall D.host.E → DenomBound θ V → ∃ (d : ℕ) (C : ℝ) (M : ℕ), 0 < d ∧ ∀ g : GA D V,
      ∃ γ ∈ GQ V, BddDen V d (γ * g) ∧ normInf θ V γ ≤ C * (GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.height θ V g : ℝ) ^ M := by
  intro D θ V hθ hO ⟨C₁, M, hd⟩
  choose d hd0 hdle hdmem using hd
  obtain ⟨-, -, -, -, -, -, -, hG, hdet, -, -⟩ := GlobalTheory.Member.latHat_eq_hat_and_gram D V
  obtain ⟨N₀, m, hN₀, hm, hint, hmem⟩ := exists_int_bounds (D.host.AA * D.host.AAbar)
    (mul_ne_zero (Formalism.L2.Pj.AA_ne_zero Formalism.IndefR.Fin.factPrincipalDatum D) (GlobalTheory.Member.LatSelfDual.AAbar_ne_zero D))
  obtain ⟨S, C₂, k, hS, hS0, hP⟩ := exists_small_frame D.host.E hO V.rank V.gramᵀ N₀ (m * N₀) hG hdet hN₀ (mul_ne_zero hm hN₀)
  have hP' := fun g : GA D V => hP (Formalism.L2.Pj.latG V g) (d g) (hd0 g)
    (GlobalTheory.Member.latG_lattice_and_completion D V g).1
    (fun x hx y hy => hint _ ((GlobalTheory.Member.LatSelfDual.selfDual V g x).2 hx y hy))
    (fun y hy => (GlobalTheory.Member.LatSelfDual.selfDual V g _).1 fun x hx => by
      rw [GlobalTheory.Member.LatSelfDual.frameForm_smul_left, Int.cast_mul, mul_assoc]
      exact hmem _ (hy x hx)) (hdmem g)
  choose P δ hP1 hP2 hP3 hP4 using hP'
  obtain ⟨T, C₃, hT, hC₃, hγ⟩ := exists_unitary_to_finite D.host.E V.rank V.gramᵀ S (GA D V) P δ (fun g => |C₂| * (d g : ℝ) ^ k) hS hS0 hP2 hP3
    fun g i j => (hP4 g i j).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  obtain ⟨e, he, hB⟩ := bddDen_of_frame D V T hT
  refine ⟨e, (∑ _τ : D.what₂.Tau, ∑ _i : Fin V.rank, ∑ _j : Fin V.rank, (2 : ℝ)) * (C₃ * (|C₂| * C₁ ^ k)), M * k,
    he, fun g => ?_⟩
  obtain ⟨γ', Q, hQ, h1, h2, h3⟩ := hγ g
  obtain ⟨γ, hγQ, hr⟩ := isRat_of_unitary V γ' h2
  refine ⟨γ, hγQ, hB g γ γ' Q hQ hr (by rw [h1]; exact hP1 g), (normInf_le hθ hr h3).trans ?_⟩
  have h4 : (d g : ℝ) ^ k ≤ C₁ ^ k * (GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.height θ V g : ℝ) ^ (M * k) := by
    rw [pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hdle g) k
  rw [mul_assoc, mul_assoc, mul_assoc]
  gcongr
end GlobalTheory.SmoothForms.Reduce
