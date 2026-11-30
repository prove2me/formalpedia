-- Prove2me | solution 1 for GlobalTheory.LetterDenom.exists_map_eq_of_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:26:31.385128+00:00
-- url     : https://prove2.me/submissions/06e2b36d-e0ec-4063-9ec7-d334bd706a1a

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_8b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterRingOverDVRPolynomialDenominators
import Theorems.hex_8d.hex_86.Thm_GlobalTheory_LetterDenom_exists_map_eq_of_constantCoeff
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LetterDenom
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
variable {σ R L : Type*} [CommRing R] [CommRing L]
namespace GlobalTheory.LetterDenom
theorem _root_.solution (φ : R →+* L) (a : σ → R) (A G : MvPolynomial σ R) (P : MvPolynomial σ L)
    (hA : MvPolynomial.eval a A = 1)
    (h : MvPolynomial.map φ A * P = MvPolynomial.map φ G) : ∃ Q, MvPolynomial.map φ Q = P := by
  let s : σ → MvPolynomial σ R := fun x => MvPolynomial.X x + MvPolynomial.C (a x)
  let t : σ → MvPolynomial σ R := fun x => MvPolynomial.X x - MvPolynomial.C (a x)
  have h1 : MvPolynomial.constantCoeff (MvPolynomial.bind₁ s A) = 1 := by
    rw [← hA]
    have : (MvPolynomial.constantCoeff : MvPolynomial σ R →+* R).comp (MvPolynomial.bind₁ s).toRingHom =
        MvPolynomial.eval a := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro x; simp [s]
    exact RingHom.congr_fun this A
  have h2 := congrArg (MvPolynomial.bind₁ fun x => MvPolynomial.map φ (s x)) h
  rw [map_mul, ← MvPolynomial.map_bind₁, ← MvPolynomial.map_bind₁] at h2
  obtain ⟨Q, hQ⟩ := exists_map_eq_of_constantCoeff φ _ _ _ h1 h2
  refine ⟨MvPolynomial.bind₁ t Q, ?_⟩
  rw [MvPolynomial.map_bind₁, hQ, MvPolynomial.bind₁_bind₁]
  have : (fun x => MvPolynomial.bind₁ (fun i => MvPolynomial.map φ (t i)) (MvPolynomial.map φ (s x))) =
      MvPolynomial.X := by
    funext x
    simp [s, t]
  rw [this, MvPolynomial.bind₁_X_left]
  rfl
end GlobalTheory.LetterDenom
