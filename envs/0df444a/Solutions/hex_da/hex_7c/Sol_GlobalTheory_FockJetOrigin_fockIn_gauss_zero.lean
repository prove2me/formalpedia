-- Prove2me | solution 1 for GlobalTheory.FockJetOrigin.fockIn_gauss_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:26:12.853016+00:00
-- url     : https://prove2.me/submissions/28569210-9cae-4825-8c1d-2d115e46162e

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_fb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FoldrHolDEqIteratedFDeriv
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPureTensorAtOriginEqThetaSeries
import Definitions.hex_2a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsOfThetaDatumInjective
import Definitions.hex_7d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetGaussianEntireOriginGridFrames
import Theorems.hex_e6.hex_e6.Thm_GlobalTheory_FockJetOrigin_cartan_eq_one
import Theorems.hex_16.hex_fe.Thm_GlobalTheory_FockJetOrigin_fock_monomial_zero
import Theorems.hex_c1.hex_bd.Thm_GlobalTheory_FockJetOrigin_frame_map
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_9b.hex_79.Thm_GlobalTheory_AevalTotalDegreeLinear_main
import Theorems.hex_ec.hex_f1.Thm_GlobalTheory_FJZero_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FockJetOrigin
theorem _root_.solution : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GlobalTheory.ChiGrid.GridData L sc} (W : G.Weil) {U : Set T} (N : GlobalTheory.FunObj.Std G U) (t : T) (j : ℕ), j + 1 ≤ D.R.m → ∀ (F : WO (G.pS (.top t j)) (G.pT (.top t j)) → ℂ) (Θ : Formalism.MainNotions.TaylorLogMetric.VC D (G.pS (.top t j)).rank (G.pT (.top t j)).rank → ℂ), Differentiable ℂ Θ → (∀ w : WO (G.pS (.top t j)) (G.pT (.top t j)), w.map (finPart D) = 0 → F w = Complex.exp (-((Real.pi * Formalism.L2.Pj.xiR D : ℝ) : ℂ) * ∑ τ, ∑ a, ∑ b, ((‖((N.frC (.top (j + 1)) τ)⁻¹ * compAt W.θ τ w * N.frC (.top j) τ) a b‖ ^ 2 : ℝ) : ℂ)) * Θ (fun τ => (N.frC (.top (j + 1)) τ)⁻¹ * compAt W.θ τ w * N.frC (.top j) τ)) → ∀ k : FVar D (G.pT (.top t j)).rank (G.pS (.top t j)).rank →₀ ℕ, GlobalTheory.FunObj.fockIn W N.frC (.top t j) F (MvPolynomial.monomial k 1) 0 = (((Real.sqrt (2 * Real.pi * Formalism.L2.Pj.xiR D) : ℝ) : ℂ)⁻¹) ^ (k.sum fun _ n => n) * Formalism.MainNotions.GL3Theta.applyAt0 D (MvPolynomial.monomial k 1) Θ := by
  intro D T L sc G W U N t j hj F Θ hΘ hF k
  have hS : ∀ τ, (N.frC (.top j) τ)ᴴ * gramAt D (G.V (.top j)) τ * N.frC (.top j) τ = 1 := fun τ =>
    GlobalTheory.FockJetOrigin.frame_map τ (N.fr_on (.top j) (by show j ≤ D.R.m; omega))
  have hT : ∀ τ, (N.frC (.top (j + 1)) τ)ᴴ * gramAt D (G.V (.top (j + 1))) τ * N.frC (.top (j + 1)) τ = 1 := fun τ =>
    GlobalTheory.FockJetOrigin.frame_map τ (N.fr_on (.top (j + 1)) hj)
  have hc1 : ∀ τ, IsCartanInv (gramAt D (G.V (.top j)) τ) (W.cart (.top j) τ) := W.cart_is (.top j) (by show j ≤ D.R.m; omega)
  have hc2 : ∀ τ, IsCartanInv (gramAt D (G.V (.top (j + 1))) τ) (W.cart (.top (j + 1)) τ) := W.cart_is (.top (j + 1)) hj
  have c1' : ∀ τ, W.cart (.top j) τ = 1 := fun τ => GlobalTheory.FockJetOrigin.cartan_eq_one (hS τ) (hc1 τ)
  have c2' : ∀ τ, W.cart (.top (j + 1)) τ = 1 := fun τ => GlobalTheory.FockJetOrigin.cartan_eq_one (hT τ) (hc2 τ)
  have c1 : W.cart (.top j) = fun (_ : D.what₂.Tau) => (1 : Matrix (Fin (G.V (.top j)).rank) (Fin (G.V (.top j)).rank) ℂ) :=
    funext c1'
  have c2 : W.cart (.top (j + 1)) =
      fun (_ : D.what₂.Tau) => (1 : Matrix (Fin (G.V (.top (j + 1))).rank) (Fin (G.V (.top (j + 1))).rank) ℂ) :=
    funext c2'
  have main := GlobalTheory.FockJetOrigin.fock_monomial_zero W.θ (S := G.V (.top j)) (T := G.V (.top (j + 1))) hS hT W.ψ_std W.θ_is F Θ hΘ hF k
  show pureTensorO W.ψ W.θ (G.V (.top j)) (G.V (.top (j + 1))) (W.cart (.top j)) (W.cart (.top (j + 1))) (N.frC (.top j))
    (N.frC (.top (j + 1))) F (MvPolynomial.monomial k 1) 0 = _
  rw [c1, c2]
  exact main
end GlobalTheory.FockJetOrigin
