-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.exists_chart_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:07:39.300753+00:00
-- url     : https://prove2.me/submissions/ce745f3c-ecf5-4500-a41f-052fb8cdcacc

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_f6.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUniqueStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_75.hex_43.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_OfMem
import Definitions.hex_ef.hex_ea.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiCurveIn
import Theorems.hex_d5.hex_31.Thm_PositivityTheory_HtPt_Ci_ne_zero_of_le
import Theorems.hex_78.hex_1d.Thm_PositivityTheory_HtPt_Ci_chartEval_ker
import Theorems.hex_ab.hex_16.Thm_PositivityTheory_HtPt_Ci_segre_update
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution {Ω K : Type} [Field Ω] [Field K] {y : (Σ k, J k) → Ω} {w : (Σ k, J k) → K}
    (h : mCoordIdeal y ≤ mCoordIdeal w) (c : (k : B) → J k) (hw : ∀ k, w ⟨k, c k⟩ ≠ 0) :
    ∃ ψ : Algebra.adjoin ℤ (Set.range fun j => segre y j / segre y c) →+* K,
      ∀ k j, ∃ hm, ψ ⟨y ⟨k, j⟩ / y ⟨k, c k⟩, hm⟩ = w ⟨k, j⟩ / w ⟨k, c k⟩ := by
  classical
  have hle : Algebra.adjoin ℤ (Set.range fun j => segre y j / segre y c) ≤ (chartEval y c).range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨∏ k, MvPolynomial.X ⟨k, j k⟩, ?_⟩
    simp [chartEval, Conj.segre]
  let π := (chartEval y c).rangeRestrict.toRingHom
  have hπ : Function.Surjective π := (chartEval y c).rangeRestrict_surjective
  let ψ' := π.liftOfSurjective hπ ⟨(chartEval w c).toRingHom, fun f hf =>
    chartEval_ker h c hw f (congrArg Subtype.val hf)⟩
  have hψ' : ∀ f, ψ' (π f) = chartEval w c f := fun f => RingHom.liftOfSurjective_comp_apply _ _ _ _
  refine ⟨ψ'.comp (Subalgebra.inclusion hle).toRingHom, fun k j => ⟨Algebra.subset_adjoin
    ⟨Function.update c k j, segre_update (fun k => ne_zero_of_le h (hw k)) k j⟩, ?_⟩⟩
  refine Eq.trans (congrArg ψ' (Subtype.ext ?_)) ((hψ' (MvPolynomial.X ⟨k, j⟩)).trans ?_)
  · exact (MvPolynomial.aeval_X (fun q : Σ k, J k => y q / y ⟨q.1, c q.1⟩) ⟨k, j⟩).symm
  · exact MvPolynomial.aeval_X _ _
end PositivityTheory.HtPt.Ci
