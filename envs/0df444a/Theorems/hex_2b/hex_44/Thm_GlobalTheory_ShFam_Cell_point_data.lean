-- Prove2me | Theorems.hex_2b.hex_44.Thm_GlobalTheory_ShFam_Cell_point_data
-- name    : GlobalTheory.ShFam.Cell.point_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:17:34.379041+00:00
-- url     : https://prove2.me/theorems/2b44c1cb-9f07-59ae-9755-0ea42dfd7b22
-- title:
--   Cell: point data
-- statement:
--   The Cell construction uses the point data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagToroidalEigenFrame.lean#L131-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagToroidalEigenFrame.lean#L131-L206

import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriIff
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_a1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsLowInv
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenFrame
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_6b.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_res_res
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_c2.hex_94.Thm_GlobalTheory_Algebraise_res_res
import Theorems.hex_2a.hex_5b.Thm_GlobalTheory_AmpleNear_res_res
import Theorems.hex_d8.hex_aa.Thm_GlobalTheory_ConstThickening_res_res
import Theorems.hex_e6.hex_52.Thm_GlobalTheory_EpsCocycle_res_res
import Theorems.hex_40.hex_ad.Thm_GlobalTheory_EtaVal_spMap_comp_spMap
import Theorems.hex_84.hex_43.Thm_GlobalTheory_FinAffineCharts_res_res
import Theorems.hex_2c.hex_04.Thm_GlobalTheory_Frames_FramedBaseChange_spMap_comp_spMap
import Theorems.hex_3f.hex_21.Thm_GlobalTheory_GenScheme_res_res
import Theorems.hex_4c.hex_e7.Thm_GlobalTheory_KS_Exist_res_res
import Theorems.hex_19.hex_89.Thm_GlobalTheory_KS_GlueDer_res_res
import Theorems.hex_63.hex_a7.Thm_GlobalTheory_LieLocFrame_res_res
import Theorems.hex_34.hex_5f.Thm_GlobalTheory_LieLocFrame_res_sum
import Theorems.hex_05.hex_e9.Thm_GlobalTheory_LocDerExt_res_res
import Theorems.hex_1d.hex_2d.Thm_GlobalTheory_NeutralLevel_spMap_comp_spMap
import Theorems.hex_86.hex_da.Thm_GlobalTheory_PrimeSection_res_res
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res
import Theorems.hex_e8.hex_34.Thm_GlobalTheory_Reg_LiftUnique_vec
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_SS_HtForm_res_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_ed.hex_35.Thm_GlobalTheory_SameZeroScheme_res_res
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c2.hex_0a.Thm_GlobalTheory_SqZero_res_res
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_55.hex_be.Thm_GlobalTheory_ZH_GlueTheta_res_res
import Theorems.hex_3e.hex_95.Thm_GlobalTheory_ZH_MultInt_spMap_comp_spMap
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_6c.hex_82.Thm_GlobalTheory_ZM_SiegelArithFamily_spMap_comp_spMap
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_a6.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Chart_res_res
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_d3.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_res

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
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Cell
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LieLocFrame (res res_sum res_res)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (spMap_comp_spMap)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] {e : F ≃+* c.F}

theorem GlobalTheory.ShFam.Cell.point_data (C : FlagCpt Z e) {V : (gen Z).Opens} (hV : IsAffineOpen V) {φV : c.F →+* Γ(gen Z, V)}
    (f₀ : EigFrame Z φV (hV.fromSpec ≫ genι Z)) (w : ∀ τ : E →+* ℂ, Equiv.Perm (Fin (Dw.mult τ)))
    (u : Coord Dw → Γ(C.Y.X, cellOpen C hV f₀ w)) (hu : IsCoord C hV f₀ w u)
    (Ω : Type) [Field Ω] (p : Spec (.of Ω) ⟶ (cellOpen C hV f₀ w).toScheme) (x : Sp Ω ⟶ gen Z)
    (hx : (p ≫ (cellOpen C hV f₀ w).ι) ≫ C.π = x) :
    ∃ (ω : Γ(gen Z, V) →+* Ω) (hω : spMap ω ≫ hV.fromSpec ≫ genι Z = x ≫ genι Z) (φΩ : c.F →+* Ω)
      (M : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) Ω),
      spMap ω ≫ hV.fromSpec = x ∧ x ≫ genStr Z = spMap φΩ ∧
      (∀ τ, InCell (M τ) (w τ)
        (fun p' => (Scheme.ΓSpecIso (.of Ω)).hom (p.appTop (coordTop C hV f₀ w u ⟨τ, p'⟩)))) ∧
      (∃ g : EigFrame Z φΩ (x ≫ genι Z), ∀ τ i, g.vec τ i = ∑ k, M τ i k • res ω hω (f₀.vec τ k)) ∧
      ∀ (g : EigFrame Z φΩ (x ≫ genι Z)) (T : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) Ω)
        (t : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Ωˣ), (∀ τ i j, i < j → T τ i j = 0) → (∀ τ i, T τ i i = t τ i) →
        (∀ τ i, g.vec τ i = ∑ j, T τ i j • ∑ k, M τ j k • res ω hω (f₀.vec τ k)) →
        C.Carries (p ≫ (cellOpen C hV f₀ w).ι) g := by sorry
