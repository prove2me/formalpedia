-- Prove2me | solution 1 for GlobalTheory.IntModelExists.maps_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:05:01.68882+00:00
-- url     : https://prove2.me/submissions/9972966a-d159-46e8-afea-a77be51a3503

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_12.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfUnifOfSubsingleton
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_a5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfUnit
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArcStatement
import Definitions.hex_e3.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantArcEigenbasisFlatBaseChangeStatement
import Definitions.hex_b4.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPidStatement
import Definitions.hex_d5.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorsThetaSectionArcWitnessBaseChangeStatement
import Definitions.hex_d3.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantEigenbasisIndependentOfWitnessStatement
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcBasisBaseChange
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_54.hex_bb.Thm_GlobalTheory_NoTorus_pmaps_id
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.IntModelExists
namespace GlobalTheory.IntModelExists
theorem _root_.solution {X Y : Scheme.{0}} {L : LB X} {F : X ⟶ X} (hF : F = 𝟙 X) {w : LB.Iso L (L.pull F)}
    (hw : w = isoPullId (idIso L) hF) {h : Y ⟶ Y} (hh : h = 𝟙 Y) {K I : Type} [Fintype K] (φ : I → K → (Y ⟶ X))
    (ε : K → ℤ) (t : ∀ i, LB.Gen (LB.LinComb L (φ i) ε)) (ht : ∀ i, (t i).IsGen) {i i' : I} (hi : i' = i) :
    ∃ hψ : ∀ k, φ i k ≫ F = h ≫ φ i' k,
      LB.Gen.Maps (LB.linCombIso w _ ε) (t i) (Out.GeneratorPullback.pullAlong L F h _ ε _ hψ (t i')) := by
  subst hi hw hh
  have hψ : ∀ k, φ i' k ≫ F = 𝟙 Y ≫ φ i' k := fun k => by rw [hF, Category.comp_id, Category.id_comp]
  exact ⟨hψ, (maps_iff _ _ (φ i') ε (t i') (t i') (𝟙 Y) _ (Out.GeneratorPullback.pullAlong_le L F _ _ _ hψ) (fun _ => rfl)).2
    (NoTorus.pmaps_id hF _ _ (ht i'))⟩
end GlobalTheory.IntModelExists
