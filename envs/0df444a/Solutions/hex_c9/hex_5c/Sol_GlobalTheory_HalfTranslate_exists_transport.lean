-- Prove2me | solution 1 for GlobalTheory.HalfTranslate.exists_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:13:34.472188+00:00
-- url     : https://prove2.me/submissions/c5875e74-9e5d-4a6c-8b24-304fc3f6f76a

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevel
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaNormalFormTranslateHalfPeriod
import Theorems.hex_1d.hex_a7.Thm_GlobalTheory_HalfTranslate_le_isoChart
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_HalfTranslate_isoVal_ne
import Theorems.hex_ef.hex_12.Thm_GlobalTheory_HalfTranslate_isoVal_trans
import Theorems.hex_40.hex_63.Thm_P2M_GlobalTheory_HalfTranslate_valAt__self_d2f5d248cd12
import Theorems.hex_94.hex_31.Thm_P2M_GlobalTheory_HalfTranslate_valAt__app_af2069a2bbd4
import Theorems.hex_b4.hex_67.Thm_GlobalTheory_FrameValue_le_chartAt
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory.KeyEq
noncomputable section
open GlobalTheory GlobalTheory.HalfTranslate
open Matrix Complex
open FrameValue
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
namespace GlobalTheory.HalfTranslate
theorem _root_.solution {A' : Over (Sp ℂ)} [GrpObj A'] {L' : LB A'.left} (hL : L.IsLB) (hL' : L'.IsLB) (φ : A' ≅ A)
    [IsMonHom φ.hom] (z₀ : Fin g → ℂ) {F : A'.left ⟶ A.left}
    (hF : ∀ z, (u.ex z ≫ φ.inv).left ≫ F = (u.ex (z + z₀)).left) {w : LB.Iso L' (L.pull F)} (hw : w.IsGen)
    {e : (Fin g → ℂ) → ℂ} (he : Differentiable ℂ e) (he0 : ∀ z, e z ≠ 0) :
    ∃ u' : HolUnif A' L' g, (∀ z, u'.ex z = u.ex z ≫ φ.inv) ∧ u'.Λ = u.Λ ∧
      ∀ j k z, ⊤ ≤ (u.ex (z + z₀)).left ⁻¹ᵁ L.U j → ⊤ ≤ (u'.ex z).left ⁻¹ᵁ L'.U k →
        u'.fr k z * isoVal w (u'.ex z).left j k = e z * u.fr j (z + z₀) := by
  have hol : ∀ (U : A'.left.Opens) (f : Γ(A'.left, U)), IsOpen {z | ⊤ ≤ (u.ex z ≫ φ.inv).left ⁻¹ᵁ U} ∧
      DifferentiableOn ℂ (fun z => valAt' (u.ex z ≫ φ.inv).left U f) {z | ⊤ ≤ (u.ex z ≫ φ.inv).left ⁻¹ᵁ U} := fun U f => by
    have h := u.hol (φ.inv.left ⁻¹ᵁ U) ((φ.inv.left.app U).hom f)
    exact ⟨h.1, h.2.congr fun z _ => (valAt'_app (u.ex z).left φ.inv.left U f).symm⟩
  let c : (Fin g → ℂ) → L.ι := fun z => chartAt hL (u.ex (z + z₀)).left
  have hc : ∀ z, ⊤ ≤ (u.ex (z + z₀)).left ⁻¹ᵁ L.U (c z) := fun z => le_chartAt hL _
  have tr : ∀ {z j}, ⊤ ≤ (u.ex (z + z₀)).left ⁻¹ᵁ L.U j → ⊤ ≤ ((u.ex z ≫ φ.inv).left ≫ F) ⁻¹ᵁ L.U j :=
    fun h => by rwa [hF]
  let fr : L'.ι → (Fin g → ℂ) → ℂ := fun k z => e z * u.fr (c z) (z + z₀) / isoVal w (u.ex z ≫ φ.inv).left (c z) k
  have key : ∀ j k z, ⊤ ≤ (u.ex (z + z₀)).left ⁻¹ᵁ L.U j → ⊤ ≤ (u.ex z ≫ φ.inv).left ⁻¹ᵁ L'.U k →
      fr k z = e z * u.fr j (z + z₀) / isoVal w (u.ex z ≫ φ.inv).left j k := fun j k z hj hk => by
    have h1 := isoVal_trans hw (tr hj) (tr (hc z)) hk hk
    rw [valAt'_self hL' _ hk, _root_.one_mul, hF] at h1
    rw [div_eq_div_iff (isoVal_ne w (tr (hc z)) hk) (isoVal_ne w (tr hj) hk), h1,
      u.fr_compat j (c z) (z + z₀) fun _ hq => ⟨hj hq, hc z hq⟩]
    ring
  refine ⟨⟨fun z => u.ex z ≫ φ.inv, fun z z' => by rw [u.ex_add, MonObj.mul_comp], fun y => ?_, u.Λ, fun z => ?_,
    u.discrete, u.full, hol, fr, fun k z hz => ?_, fun k z hz => ?_, fun k k' z hz => ?_⟩, fun _ => rfl, rfl,
    fun j k z hj hk => ?_⟩
  · obtain ⟨z, hz⟩ := u.ex_onto (y ≫ φ.hom)
    exact ⟨z, by simp [hz]⟩
  · rw [← u.ker, Iso.comp_inv_eq, MonObj.one_comp]
  · have hs : Differentiable ℂ fun z : Fin g → ℂ => z + z₀ := by fun_prop
    have n1 := (u.hol (L.U (c z)) 0).1.mem_nhds (hc z)
    have n2 := (hol (L'.U k) 0).1.mem_nhds hz
    obtain ⟨o3, d3⟩ := hol _ (w.s (fun _ => c z, k)).val
    have d1 : DifferentiableAt ℂ (fun y => u.fr (c z) (y + z₀)) z :=
      ((u.fr_hol (c z)).differentiableAt n1).comp z (hs z)
    have d2 : DifferentiableAt ℂ (fun y => isoVal w (u.ex y ≫ φ.inv).left (c z) k) z :=
      d3.differentiableAt (o3.mem_nhds (le_isoChart (tr (hc z)) hz))
    refine (((he z).fun_mul d1).fun_mul (d2.fun_inv (isoVal_ne w (tr (hc z)) hz))).congr_of_eventuallyEq ?_
      |>.differentiableWithinAt
    filter_upwards [hs.continuous.continuousAt.preimage_mem_nhds n1, n2] with y h1 h2
    exact (key _ k y h1 h2).trans (div_eq_mul_inv _ _)
  · exact div_ne_zero (mul_ne_zero (he0 z) (u.fr_ne _ _ (hc z))) (isoVal_ne w (tr (hc z)) hz)
  · have hk : ⊤ ≤ (u.ex z ≫ φ.inv).left ⁻¹ᵁ L'.U k := fun _ hq => (hz hq).1
    have hk' : ⊤ ≤ (u.ex z ≫ φ.inv).left ⁻¹ᵁ L'.U k' := fun _ hq => (hz hq).2
    have h1 := isoVal_trans hw (tr (hc z)) (tr (hc z)) hk hk'
    rw [valAt'_self hL _ (tr (hc z)), _root_.one_mul] at h1
    show _ / _ = _ * (_ / _)
    rw [← mul_div_assoc, div_eq_div_iff (isoVal_ne w (tr (hc z)) hk) (isoVal_ne w (tr (hc z)) hk'), ← h1]
    ring
  · exact (congrArg (· * _) (key j k z hj hk)).trans (div_mul_cancel₀ _ (isoVal_ne w (tr hj) hk))
end GlobalTheory.HalfTranslate
