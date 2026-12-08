-- Prove2me | solution 1 for GlobalTheory.ZH.baseFacts_hasGeo_exists_clos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:00:58.367989+00:00
-- url     : https://prove2.me/submissions/cebddda0-39a1-43c3-a68a-ea70c0b1ab49

import Mathlib
import Definitions.hex_de.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseFactsOfIsEE
import Definitions.hex_53.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasGradedChartsNearGenericPointClosureStatement
import Definitions.hex_55.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyAbelianSchemeProjectiveClosureStatement
import Definitions.hex_0a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyClosureExtensionAbelianSchemeStatement
import Definitions.hex_1a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureTestsExistAndReductionIndependentStatement
import Definitions.hex_b4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasGeometricTestOfHasUniformisedTestStatement
import Definitions.hex_b9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibreEqSpecialFibreOfReductionIndepStatement
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseFactsHasGeoExistsClos
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_49.hex_5b.Thm_GlobalTheory_T_closure_tests_exist_and_reduction_independent
import Theorems.hex_63.hex_30.Thm_GlobalTheory_T_fibre_eq_specialFibre_of_reduction_indep
import Theorems.hex_60.hex_f0.Thm_GlobalTheory_T_hasGeometricTest_of_hasUniformisedTest
import Theorems.hex_e5.hex_f4.Thm_GlobalTheory_T_hasGradedCharts_near_generic_point_closure
import Theorems.hex_48.hex_8b.Thm_GlobalTheory_T_nonempty_abelianSchemeProjectiveClosure
import Theorems.hex_58.hex_98.Thm_GlobalTheory_T_nonempty_closureExtension_abelianScheme
import Theorems.hex_aa.hex_f1.Thm_GlobalTheory_ZH_baseFacts_of_isEE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH
namespace GlobalTheory.ZH
theorem _root_.solution : GlobalTheory.UT.LL → UTorsSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), S.Big → ρ.HasU → S.Over₀ M U₀ → S.IsEE M U₀ EE → BaseFacts S M U₀ EE ∧ ρ.HasGeo ∧ ∃ (Q : Clos ρ M U₀ EE) (ex : Q.Ext), ex.core.HasTests ∧ ex.core.Indep ∧ ex.core.Fib ∧ ex.core.HasCharts := by
  intro hL hT o Ω _ _ _ _ S ρ M U₀ EE hB hU hO hE
  have hTests : S.HasTests := by
    intro p _ y hy
    obtain ⟨_, _, τ, _⟩ := hU p y hy ∅
    exact ⟨τ⟩
  have hF : BaseFacts S M U₀ EE := baseFacts_of_isEE o Ω S M U₀ EE hTests hO hE
  have hG : ρ.HasGeo := GlobalTheory.T.hasGeometricTest_of_hasUniformisedTest hL hT o Ω S ρ hB hU
  obtain ⟨Q⟩ := GlobalTheory.T.nonempty_abelianSchemeProjectiveClosure hL o Ω S ρ M U₀ EE hF
  obtain ⟨ex⟩ := GlobalTheory.T.nonempty_closureExtension_abelianScheme hL o Ω S ρ M U₀ EE hF Q
  obtain ⟨h₁, h₂⟩ := GlobalTheory.T.closure_tests_exist_and_reduction_independent hL o Ω S ρ M U₀ EE hF Q ex hB hG
  have h₃ : ex.core.Fib := GlobalTheory.T.fibre_eq_specialFibre_of_reduction_indep ex.core h₂
  exact ⟨hF, hG, Q, ex, h₁, h₂, h₃, GlobalTheory.T.hasGradedCharts_near_generic_point_closure hL o Ω S ρ M U₀ EE hF Q ex hB hG h₃⟩
end GlobalTheory.ZH
