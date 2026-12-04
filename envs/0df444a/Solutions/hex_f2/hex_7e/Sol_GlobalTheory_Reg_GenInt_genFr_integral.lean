-- Prove2me | solution 1 for GlobalTheory.Reg.GenInt.genFr_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:30:55.047313+00:00
-- url     : https://prove2.me/submissions/44ba2120-a8a7-44a9-926e-d976a17512f3

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameChangeIntegralInvertibleMatrix
import Definitions.hex_31.hex_36.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NonemptyLift
import Definitions.hex_e9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsModelChartGenericPointComponentStatement
import Definitions.hex_50.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TieBaseChange
import Definitions.hex_59.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFrPtTie
import Definitions.hex_96.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FramedPointIntegralIntegralCellAnyModelStatement
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_b9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsCombAtIffCoordinateCombination
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_fb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartFiniteType
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralPivotDecomposition
import Definitions.hex_8a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericFrameIntegralOffFinitelyManyFunctions
import Theorems.hex_45.hex_33.Thm_GlobalTheory_Reg_GenInt_exists_finset_of_lift
import Theorems.hex_13.hex_ad.Thm_Formalism_L2_Pj_isGenFr_genFr
import Theorems.hex_66.hex_11.Thm_GlobalTheory_ModelPoints_existsUnique_chartHom
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_Reg_MChart_nonempty_lift
import Theorems.hex_55.hex_75.Thm_GlobalTheory_T_exists_modelChart_genericPoint_component
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_b3.hex_1a.Thm_P2M_GlobalTheory_LiftBaseChange_spMap_comp__61d589053ff2
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.GenInt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.Reg.GenInt
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), FrBC Xo c → ∀ (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (h : GenFrEx Xo c) (Z : Comp Xo c), ∃ S : Finset (Om Z), (∀ s ∈ S, s ≠ 0) ∧ ∀ (T : CDVR) (io : c.F →+* T.Fr), letI := io.toAlgebra; ∀ ψ : Om Z →ₐ[c.F] T.Fr, (∀ s ∈ S, vV T.V (ψ s) = 0) → ∀ z : FrPt Xo c T.Fr, FrMap ψ (genFr h Z) z → Integral T io z := by
  intro hT E _ _ _ H Dw l Xo c hbc Y h Z
  obtain ⟨M, hM⟩ := GlobalTheory.T.exists_modelChart_genericPoint_component hT E H Dw l Xo c Y Z
  let xF : Sp (Om Z) ⟶ Xo.XF c := spMap (algebraMap (kap Z) (Om Z)) ≫ genSp Z
  have hpt : ∀ p, genSp Z p = genPt Z := fun p => Scheme.fromSpecResidueField_apply _ p
  obtain ⟨f, hf, -⟩ := GlobalTheory.ModelPoints.existsUnique_chartHom M.hU (Om Z) (xF ≫ Y.j) (by
    show Y.j (genSp Z _) ∈ M.U
    rw [hpt]; exact hM)
  have hs : xF ≫ pullback.snd _ _ = spMap (algebraMap c.F (Om Z)) := by
    have e : genSp Z ≫ strK = spMap (algebraMap c.F (kap Z)) := (Spec.map_preimage _).symm
    rw [IsScalarTower.algebraMap_eq c.F (kap Z) (Om Z), ← Formalism.L2.PjFree.spMap_comp', ← e]
    exact Category.assoc _ _ _
  obtain ⟨Λ⟩ := GlobalTheory.Reg.MChart.nonempty_lift E H Dw l Xo c _ _ Y M (Om Z) f xF hs hf.symm
  have ex : xF ≫ pullback.fst _ _ = (genFr h Z).x := (Category.assoc _ _ _).trans (isGenFr_genFr h Z).1.symm
  rw [ex] at Λ
  exact exists_finset_of_lift hT hbc M f (genFr h Z) Λ
end GlobalTheory.Reg.GenInt
