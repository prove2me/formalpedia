-- Prove2me | solution 1 for GlobalTheory.CMSpreadCompare.exists_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:51:57.801147+00:00
-- url     : https://prove2.me/submissions/38d75348-906f-488a-9ef7-09dae22eceed

import Mathlib
import Definitions.hex_89.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAlgFamilyIff
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_27.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPicardGroup
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_a6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsOfFinOrderOfQuadratic
import Theorems.hex_80.hex_28.Thm_GlobalTheory_PureType_period_w0_smul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CMSpreadCompare
open GlobalTheory.PureType GlobalTheory.IndefiniteRowSideFullHecke.CMUniformizationSpread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CMSpreadCompare
theorem _root_.solution {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {P : D.La →+ (Fin g → ℂ)}
    (hP : IsPeriod D ty P) (ρ : ℂ) :
    ∃ s : ℤ, ∀ a ∈ lat hP ρ, ((D.EF (H.w0 • a) a).natAbs : ℤ) = s * D.EF (H.w0 • a) a := by
  obtain ⟨Hm, -, hpos, hE⟩ := hP.2.2.2.2
  have key : ∀ a ∈ lat hP ρ, ∃ r : ℝ, 0 ≤ r ∧ (D.EF (H.w0 • a) a : ℝ) = ρ.im * r := fun a ha => by
    have h1 := hE (H.w0 • a) a
    have h2 := hE a a
    rw [D.alt, Int.cast_zero] at h2
    have h0 : 0 ≤ (hermForm Hm (P a) (P a)).re := by
      by_cases hz : P a = 0
      · simp [hz, hermForm]
      · exact (hpos _ hz).le
    have h3 : hermForm Hm (P (H.w0 • a)) (P a) = ((1 + ρ) / 2) * hermForm Hm (P a) (P a) := by
      rw [period_w0_smul hP ha, hermForm, hermForm, smul_dotProduct, smul_eq_mul]
    rw [h3, Complex.mul_im, h2] at h1
    exact ⟨(hermForm Hm (P a) (P a)).re / 2, by positivity, by rw [← h1]; simp; ring⟩
  rcases le_total 0 ρ.im with h | h
  · refine ⟨1, fun a ha => ?_⟩
    obtain ⟨r, hr, e⟩ := key a ha
    have : (0 : ℝ) ≤ D.EF (H.w0 • a) a := e ▸ mul_nonneg h hr
    rw [_root_.one_mul, Int.natAbs_of_nonneg (by exact_mod_cast this)]
  · refine ⟨-1, fun a ha => ?_⟩
    obtain ⟨r, hr, e⟩ := key a ha
    have : (D.EF (H.w0 • a) a : ℝ) ≤ 0 := e ▸ mul_nonpos_of_nonpos_of_nonneg h hr
    rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (by exact_mod_cast this)]
end GlobalTheory.CMSpreadCompare
