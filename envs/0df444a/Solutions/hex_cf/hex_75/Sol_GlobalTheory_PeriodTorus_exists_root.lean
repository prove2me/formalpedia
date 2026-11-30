-- Prove2me | solution 1 for GlobalTheory.PeriodTorus.exists_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:19:58.331825+00:00
-- url     : https://prove2.me/submissions/aacc68a9-82dd-462f-a551-d5c563ccd686

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_ba.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_TorusAtExistsOfParts
import Definitions.hex_68.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ConjEqNegOfSqEqNegNat
import Definitions.hex_2d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsTorusOfPeriodHermitian
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.PeriodTorus
open Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {g : ℕ}
namespace GlobalTheory.PeriodTorus
theorem _root_.solution (Hm : Matrix (Fin g) (Fin g) ℂ) (hH : Hm.IsHermitian)
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) :
    ∃ φ : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ z w, ∑ i, φ z i * conj (φ w i) = hermForm Hm z w) ∧
      ∀ d : Fin g → ℂ, Commute Hm (diagonal d) → ∀ z, φ (fun k => d k * z k) = fun k => d k * φ z k := by
  have hP : Hm.PosDef := PosDef.of_dotProduct_mulVec_pos hH fun x hx => by
    have h1 := hpos (star x) (by simpa using hx)
    rw [hermForm, star_star] at h1
    exact Complex.pos_iff.2 ⟨h1, (hH.im_star_dotProduct_mulVec_self x).symm⟩
  set S := CFC.sqrt Hm with hS
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg Hm
  have hSH : S.IsHermitian := (nonneg_iff_posSemidef.1 hS0).isHermitian
  have hSS : S * S = Hm := CFC.sqrt_mul_sqrt_self Hm hP.posSemidef.nonneg
  have hform (z w : Fin g → ℂ) : ∑ i, (z ᵥ* S) i * conj ((w ᵥ* S) i) = hermForm Hm z w := by
    have : star (w ᵥ* S) = S *ᵥ star w := by rw [star_vecMul, hSH.eq]
    rw [hermForm, ← hSS, ← mulVec_mulVec, dotProduct_mulVec, ← this]
    rfl
  have hinj : Function.Injective (S.vecMulLinear) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra h
    have := hpos z h
    rw [← hform, show z ᵥ* S = 0 from hz] at this
    simp at this
  refine ⟨S.vecMulLinear.linearEquivOfInjective hinj rfl, hform, fun d hd z => ?_⟩
  have hc : Commute S (diagonal d) := hd.cfcₙ_nnreal _
  have e (x : Fin g → ℂ) : (fun k => d k * x k) = x ᵥ* diagonal d := by
    ext k; simp [vecMul_diagonal, mul_comm]
  rw [e, e]
  change (z ᵥ* diagonal d) ᵥ* S = (z ᵥ* S) ᵥ* diagonal d
  rw [vecMul_vecMul, vecMul_vecMul, hc.eq]
end GlobalTheory.PeriodTorus
