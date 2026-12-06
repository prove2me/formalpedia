-- Prove2me | solution 1 for GlobalTheory.GeneratorFrame.thFrame_of_spanning
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:16:49.051602+00:00
-- url     : https://prove2.me/submissions/f20545df-417e-406d-a662-d4f03315868a

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_71.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsThetaOfNonunit
import Definitions.hex_45.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsUnitOfGenerates
import Definitions.hex_23.hex_09.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralDegenerationFamilyBaseChangeExtensionFie
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_4a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaFrameExpansionFramedPointGenerator
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_95.hex_50.Thm_GlobalTheory_FieldBaseChange_expandsG_bijective
import Theorems.hex_88.hex_23.Thm_GlobalTheory_GeneratorFrame_secLin_of_secScal
import Theorems.hex_e4.hex_df.Thm_GlobalTheory_IndivisibleSection_exists_pull_val
import Theorems.hex_e6.hex_43.Thm_GlobalTheory_T_expansion_of_integral_section_is_integral
import Theorems.hex_2f.hex_9f.Thm_GlobalTheory_ThetaLocalDomain_main
import Theorems.hex_03.hex_44.Thm_GlobalTheory_ThetaNu_isUnit_of_generates
import Theorems.hex_1f.hex_7c.Thm_GlobalTheory_ThetaSectionTest_exists_isTheta_of_dvr
import Theorems.hex_d2.hex_98.Thm_GlobalTheory_ThetaSectionTest_spans_iff_nonzero
import Theorems.hex_9a.hex_3b.Thm_GlobalTheory_expandsAt_sub
import Theorems.hex_9e.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_of_sval
import Theorems.hex_82.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_weightIndep
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.GeneratorFrame
theorem solution (hL : Laws) {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
    (hϖ : Irreducible ϖ) {D : DegData V (maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G)
    (ϑ : H0 U.LG.L 1) (hsp : ∀ s : H0 U.LG.L 1, ∃ b : V, SecIsMul G.hom b s ϑ)
    (F : Type) [Field F] [Algebra (FractionRing V) F] (σ : U.toUnifPre.SecGF F 1)
    (hσ : GeneratorPullback.SecScal U.LG.L (fun _ : Fin 1 => UnifPre.gFK (R := V) (G := G) F) (fun _ => ((1 : ℕ) : ℤ)) σ
      (fun _ : Fin 1 => 𝟙 G.left) (fun _ => ((1 : ℕ) : ℤ)) ϑ (UnifPre.gFK (R := V) (G := G) F) 1)
    (θ : Fam D.toPre F 1) (hθ : U.toUnifPre.ExpandsG F 1 σ θ) : ThFrame D ϖ F θ := by
  obtain ⟨ϑ₀, h₀, -⟩ := ThetaSectionTest.exists_isTheta_of_dvr hL V D A G U
  have hϑ : IsTheta U ϑ := ThetaLocalDomain.main hL V _ le_rfl D A G U ϑ
    ((ThetaSectionTest.spans_iff_nonzero hL.globalFns hL.secBaseChange le_rfl U h₀ ϑ).1 hsp)
  obtain ⟨sK, hsK⟩ := IndivisibleSection.exists_pull_val U.LG.isLB ϑ (pullback.fst G.hom (jK V))
    (φ' := fun _ : Fin 1 => pullback.fst G.hom (jK V)) (ε' := fun _ => ((1 : ℕ) : ℤ))
    (fun U _ h => by simp only [Category.comp_id])
  obtain ⟨E, hE, -⟩ := (U.expand 1 le_rfl).1 sK
  obtain ⟨g, hgE, hg⟩ := GlobalTheory.T.expansion_of_integral_section_is_integral V ϖ hϖ D A G U.toUnifPre 1 ϑ sK
    (SectionScalarValuation.secScal_of_sval U.LG.isLB fun y J hJ => (hsK _ _ y J hJ).symm) E hE
  obtain ⟨θ', hθ'⟩ := FamBaseChange.main hL.globalFns V (maximalIdeal V) D 1 E g hg F
  have hx : U.toUnifPre.ExpandsG F 1 σ θ' := ⟨1, fun _ => 1, fun _ => ϑ, fun _ => g, fun _ e => hgE e,
    secLin_of_secScal _ hσ, fun α => secLin_of_secScal _ (hθ' α)⟩
  obtain rfl : θ = θ' :=
    ((FieldBaseChange.expandsG_bijective U.toUnifPre F hL.globalFns le_rfl (U.expand 1 le_rfl)).1 σ).unique hθ hx
  refine ⟨g 0, θ.s 0, hθ' 0, fun _ => rfl, ?_⟩
  rintro ⟨g', hg''⟩
  have hg' : SecIsMul D.toPre.P.A.hom ϖ (g 0) g' := hg''
  obtain ⟨f, hfE, hf⟩ := hϑ 0
  have hd := GlobalTheory.expandsAt_sub V _ D A G U.toUnifPre 0 1 ϑ ϑ SecOps.secZero f g
    (fun α => SecOps.secAdd (f α) (SecOps.secNeg (g α))) (fun j => (sub_self _).symm)
    (fun α j => (sub_eq_add_neg _ _).symm) hfE (hgE 0)
  obtain ⟨h, hh⟩ := (GlobalTheory.ExtDiv.main V ϖ hϖ D A G U.toUnifPre 0 1 0 _).1
    (WeightPf.weightIndep V _ D A G U.toUnifPre 0 1 _ _ (fun j => map_zero _) hd 0)
  rw [zero_add, pow_one] at hh
  refine hϖ.not_isUnit (ThetaNu.isUnit_of_generates (t := SecOps.secAdd h g') hf fun j => ?_)
  have e₁ : (f 0).f j + - (g 0).f j = _ := hh j
  have e₂ := hg' j
  show _ = _ * (h.f j + g'.f j)
  rw [mul_add, ← e₁, ← e₂, neg_add_cancel_right]
