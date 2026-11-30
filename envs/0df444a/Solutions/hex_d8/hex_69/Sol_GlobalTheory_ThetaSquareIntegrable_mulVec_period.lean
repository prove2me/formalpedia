-- Prove2me | solution 1 for GlobalTheory.ThetaSquareIntegrable.mulVec_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:48:05.06664+00:00
-- url     : https://prove2.me/submissions/abe7a647-8268-44e2-b4f2-af0beaf57de4

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExpMulThetaCharAutomorphy
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_98.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaCharHalfDifferentiableNeZeroFamilies
import Definitions.hex_49.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2OfAnalyticGenerator
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries Matrix Topology
open GlobalTheory GlobalTheory.ThetaSquareIntegrable
namespace GlobalTheory.ThetaSquareIntegrable
theorem _root_.solution {g : ℕ} {La : Type} [AddCommGroup La] (P : La →+ (Fin g → ℂ))
    (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] La) (h τ : Matrix (Fin g) (Fin g) ℂ)
    (per : ∀ k, h *ᵥ (P (bas (Pi.single (.inl k) 1))) = Pi.single k 1 ∧
      h *ᵥ (P (bas (Pi.single (.inr k) 1))) = τ *ᵥ (Pi.single k 1)) (u : Fin g ⊕ Fin g → ℤ) :
    h *ᵥ P (bas u) = (fun i => (u (.inl i) : ℂ)) + τ *ᵥ (fun i => (u (.inr i) : ℂ)) := by
  let A : (Fin g ⊕ Fin g → ℤ) →+ (Fin g → ℂ) :=
    (Matrix.mulVecLin h).toAddMonoidHom.comp (P.comp bas.toLinearMap.toAddMonoidHom)
  let B : (Fin g ⊕ Fin g → ℤ) →+ (Fin g → ℂ) := AddMonoidHom.mk'
    (fun u => (fun i => (u (.inl i) : ℂ)) + τ *ᵥ (fun i => (u (.inr i) : ℂ))) (by
      intro a b
      have : (fun i => ((a + b) (.inr i) : ℂ)) = (fun i => (a (.inr i) : ℂ)) + (fun i => (b (.inr i) : ℂ)) := by
        funext i; simp
      rw [this, Matrix.mulVec_add]
      funext i; simp; ring)
  have : A.toIntLinearMap = B.toIntLinearMap := by
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    rcases j with k | k
    · have := (per k).1
      have e : (fun i => ((Pi.single (Sum.inl k) 1 : Fin g ⊕ Fin g → ℤ) (.inr i) : ℂ)) = 0 := by
        funext i; simp
      change h *ᵥ (P (bas (Pi.single (.inl k) 1))) = (fun i => ((Pi.single (Sum.inl k) 1 : Fin g ⊕ Fin g → ℤ) (.inl i) : ℂ)) + τ *ᵥ (fun i => ((Pi.single (Sum.inl k) 1 : Fin g ⊕ Fin g → ℤ) (.inr i) : ℂ))
      rw [this, e]
      funext i; by_cases hi : i = k <;> simp [Pi.single_apply, hi]
    · have := (per k).2
      have e : (fun i => ((Pi.single (Sum.inr k) 1 : Fin g ⊕ Fin g → ℤ) (.inr i) : ℂ)) = Pi.single k 1 := by
        funext i; by_cases hi : i = k <;> simp [Pi.single_apply, hi]
      change h *ᵥ (P (bas (Pi.single (.inr k) 1))) = (fun i => ((Pi.single (Sum.inr k) 1 : Fin g ⊕ Fin g → ℤ) (.inl i) : ℂ)) + τ *ᵥ (fun i => ((Pi.single (Sum.inr k) 1 : Fin g ⊕ Fin g → ℤ) (.inr i) : ℂ))
      rw [this, e]
      funext i; simp
  exact LinearMap.congr_fun this u
end GlobalTheory.ThetaSquareIntegrable
