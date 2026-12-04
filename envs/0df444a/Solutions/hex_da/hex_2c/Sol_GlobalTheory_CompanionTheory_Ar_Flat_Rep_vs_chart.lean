-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Rep.vs_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:19:31.677626+00:00
-- url     : https://prove2.me/submissions/dafaf83d-3260-4c61-9e56-fc9806589a99

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_d3.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEqSpanOfIsFrameAt
import Definitions.hex_c0.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundOfFlag
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_0b.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValFam
import Definitions.hex_a0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombMatrixMulStatement
import Definitions.hex_4e.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombIdentityMatrixStatement
import Definitions.hex_a5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenvectorLinearCombinationStatement
import Definitions.hex_9d.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombFieldExtensionStatement
import Definitions.hex_7c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameFieldExtensionStatement
import Definitions.hex_66.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemSpanOfIotaMultiProportionalStatement
import Definitions.hex_ac.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiChangeOfBasisDetStatement
import Definitions.hex_bd.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiNeZeroOfLinIndepStatement
import Definitions.hex_e0.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentSpecializationTangentCombStatement
import Definitions.hex_a3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentSpecializationFieldExtStatement
import Definitions.hex_0f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointCmEigenFrameStatement
import Definitions.hex_f6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEigenLineGenerator
import Theorems.hex_bf.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_val_mul
import Theorems.hex_32.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_val_inv
import Theorems.hex_5d.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_expand
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Rep
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {U : Set (Xo.XF c)}
variable (Z : CptOver Y U) (τ : E →+* ℂ) (a : ⋀[Z.Ω]^D.p Z.V) (b : ⋀[Z.Ω]^D.q Z.V)
variable {Z τ a b}
namespace GlobalTheory.CompanionTheory.Ar.Flat.Rep
theorem _root_.solution {F : Type} [Field F] {βF : c.F →+* F} {y : Sp F ⟶ Xo.XF c}
    {h : genPt (Z.ξ₀ ≫ Y.j) ⤳ centre (y ≫ Y.j)} {c₁ : Fin D.p → Z.V} {c₂ : Fin D.q → Z.V} {α₀ κ₀ : Z.Ω}
    {v₀ v : Vecs y D.p} {w₀ w : Vecs y D.q} {r₀ : F} {b₁ : Fin D.p → Z.V} {b₂ : Fin D.q → Z.V} {α κ : Z.Ω}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (f₁ : (Z.eig τ).IsFrameAt c₁ ⟨_, h⟩) (f₂ : (Z.eig (ComplexEmbedding.conjugate τ)).IsFrameAt c₂ ⟨_, h⟩)
    (ea₀ : a = α₀ • exteriorPower.ιMulti Z.Ω D.p c₁) (eb₀ : b = κ₀ • exteriorPower.ιMulti Z.Ω D.q c₂)
    (hv₀ : IsValFam Z y c₁ v₀) (hw₀ : IsValFam Z y c₂ w₀) (hfr₀ : IsFramed U τ βF y v₀ w₀)
    (hr₀ : ValAt (Z.ξ₀ ≫ Y.j) (y ≫ Y.j) (α₀ / κ₀) r₀) (hfr : IsFramed U τ βF y v w)
    (ea : a = α • exteriorPower.ιMulti Z.Ω D.p b₁) (eb : b = κ • exteriorPower.ιMulti Z.Ω D.q b₂)
    (hv : IsValFam Z y b₁ v) (hw : IsValFam Z y b₂ w) :
    ∃ (A : Matrix (Fin D.p) (Fin D.p) F) (B : Matrix (Fin D.q) (Fin D.q) F), (∀ i, IsComb (A i) v₀ (v i)) ∧
      (∀ j, IsComb (B j) w₀ (w j)) ∧ A.det ≠ 0 ∧ B.det ≠ 0 ∧
      ValAt (Z.ξ₀ ≫ Y.j) (y ≫ Y.j) (α / κ) (r₀ * B.det / A.det) := by
  have hα : α ≠ 0 := by rintro rfl; exact ha (by rw [ea, zero_smul])
  have hκ : κ ≠ 0 := by rintro rfl; exact hb (by rw [eb, zero_smul])
  have hα₀ : α₀ ≠ 0 := by rintro rfl; exact ha (by rw [ea₀, zero_smul])
  have hκ₀ : κ₀ ≠ 0 := by rintro rfl; exact hb (by rw [eb₀, zero_smul])
  have w₁ : exteriorPower.ιMulti Z.Ω D.p b₁ = (α₀ / α) • exteriorPower.ιMulti Z.Ω D.p c₁ := by
    rw [div_eq_inv_mul, mul_smul, ← ea₀, ea, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have w₂ : exteriorPower.ιMulti Z.Ω D.q b₂ = (κ₀ / κ) • exteriorPower.ιMulti Z.Ω D.q c₂ := by
    rw [div_eq_inv_mul, mul_smul, ← eb₀, eb, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  obtain ⟨A, hA, dA, vA⟩ := expand Z h τ _ f₁ hv₀ hv hfr₀.2.2.1 hfr.2.2.1 (div_ne_zero hα₀ hα) w₁
  obtain ⟨B, hB, dB, vB⟩ := expand Z h _ _ f₂ hw₀ hw hfr₀.2.2.2 hfr.2.2.2 (div_ne_zero hκ₀ hκ) w₂
  refine ⟨A, B, hA, hB, dA, dB, ?_⟩
  have := val_mul (val_mul hr₀ vB) (val_inv vA dA)
  have e : α₀ / κ₀ * (κ₀ / κ) * (α₀ / α)⁻¹ = α / κ := by field_simp
  rw [e] at this
  rw [div_eq_mul_inv (r₀ * B.det)]
  exact this
end GlobalTheory.CompanionTheory.Ar.Flat.Rep
