-- Prove2me | solution 1 for GlobalTheory.UT.ThetaAverage.txFrame_translate
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:17:00.760145+00:00
-- url     : https://prove2.me/submissions/818621aa-ce55-484f-afb8-0d4317feb85d

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_d1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ShortestVectorStrictOfMul
import Definitions.hex_71.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLeOnFinset
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffRecoveryByTorsionAverages
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_de.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantEqSumThetaTermsOddMultiple
import Definitions.hex_6b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsSymmetricFrameAndTerms
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCoset
import Definitions.hex_2b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SubsingletonIffUnitThetaConst
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTerms
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Theorems.hex_d6.hex_8f.Thm_GlobalTheory_UT_SymFrame_exists_kap
import Theorems.hex_82.hex_30.Thm_GlobalTheory_UT_SymFrame_exists_nu
import Theorems.hex_f6.hex_09.Thm_GlobalTheory_UT_ThetaAverage_val_translate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.ThetaAverage
open GlobalTheory.TorusExt GlobalTheory.UT.CoefBasic GlobalTheory.UT.TorsionValue
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
theorem solution [IsNoetherianRing R] (hM : MulPullSt) {N : ℕ} (hN : Odd N) {t : Multiplicative D.X →* Fˣ}
    (htN : t ^ N = 1) {p q : QkPt D F N} {g₀ : GtPtF D F} (hy : q.y = p.y) (ht : IsTor t g₀) (hadd : p.g.IsAdd g₀ q.g)
    {w : Frm D F N p.g.b} {w' : Frm D F N q.g.b} (hw : TXFrame N p w) (hw' : TXFrame N q w') (z J)
    (hJ : Good D.P.L z J) : (val w' (𝟙 _) z J).val =
      cstH z (t (Multiplicative.ofAdd p.y) ^ ((N + 1) / 2)).val * (val w (𝟙 _) z J).val := by
  obtain ⟨hb, hs⟩ := val_translate ht hadd
  obtain ⟨ν, hν⟩ := SymFrame.exists_nu (D := D) hM N
  obtain ⟨κ, hκ⟩ := SymFrame.exists_kap (D := D) hM N
  let u : ((TF (R := R) F).left.presheaf.stalk z)ˣ :=
    Units.map (cstH (R := R) z).toMonoidHom (t (Multiplicative.ofAdd p.y))
  have uN : u ^ N = 1 := by rw [← map_pow, ← MonoidHom.pow_apply, htN, MonoidHom.one_apply, map_one]
  have a₁ := hw.2.1 ν hν z J hJ
  have a₂ := hw.2.2 κ hκ z J hJ
  have b₁ := hw'.2.1 ν hν z J hJ
  have b₂ := hw'.2.2 κ hκ z J hJ
  have c₁ : val (q.g.s q.y) (𝟙 _) z J = u * val (p.g.s p.y) (𝟙 _) z J := by
    rw [hy]; exact Units.ext (hs p.y z J hJ)
  have c₂ : val ν q.g.b.left z J = val ν p.g.b.left z J := by rw [hb]
  have c₃ : val κ q.g.b.left z J = val κ p.g.b.left z J := by rw [hb]
  have c₄ : val (D.psi q.y) (jFK (R := R) F) z J = val (D.psi p.y) (jFK (R := R) F) z J := by rw [hy]
  rw [c₁, c₂, _root_.mul_assoc, ← a₁] at b₁
  rw [c₃, c₄, ← a₂] at b₂
  have b₃ := mul_right_cancel b₂
  obtain ⟨k, rfl⟩ := hN
  have alg : ∀ {U : Type} [CommGroup U] (x y u : U), x ^ 2 = u * y ^ 2 → x ^ (2 * k + 1) = y ^ (2 * k + 1) →
      u ^ (2 * k + 1) = 1 → x = u ^ (k + 1) * y := by
    intro U _ x y u h₁ h₂ h₃
    have a₁ := congrArg Additive.ofMul h₁
    have a₂ := congrArg Additive.ofMul h₂
    have a₃ := congrArg Additive.ofMul h₃
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow, ofMul_one] at a₁ a₂ a₃ ⊢
    linear_combination (norm := module) a₂ - k • a₁ - a₃
  rw [alg _ _ _ b₁ b₃ uN, show (2 * k + 1 + 1) / 2 = k + 1 by omega, Units.val_mul, ← map_pow]
  rfl
