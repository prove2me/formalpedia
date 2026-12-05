-- Prove2me | solution 1 for GlobalTheory.SubgroupUnfold.muF_lact_iso
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:05:55.514377+00:00
-- url     : https://prove2.me/submissions/3a13d55d-9d3c-4544-a51e-43ae27f1b1a0

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_b3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalIsometryMapsFlagDomainFrames
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalSetConjFiniteIndexSubgroup
import Theorems.hex_46.hex_c9.Thm_GlobalTheory_SubgroupUnfold_dom_lact_iso
import Theorems.hex_72.hex_a6.Thm_GlobalTheory_SubgroupUnfold_gram_lact_iso
import Theorems.hex_c9.hex_5b.Thm_GlobalTheory_SubgroupUnfold_isIsom_inv
import Theorems.hex_fb.hex_29.Thm_GlobalTheory_Unfold_cpt_lact
import Theorems.hex_02.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.SubgroupUnfold
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem solution (X : Data E r) {h : GL (Fin r) E} (hh : IsIsom X.Gm h) (x0 : Frame X.Ψ r) :
    muF X (lact h x0) = muF X x0 := by
  have h1 : OmF X (lact h x0) = OmF X x0 := by
    ext z
    show cpt X (lact h x0) z ∈ X.dom ↔ cpt X x0 z ∈ X.dom
    rw [GlobalTheory.Unfold.cpt_lact]
    refine ⟨fun hz => ?_, dom_lact_iso X hh⟩
    have := dom_lact_iso X (isIsom_inv hh) hz
    rwa [FundSetPf.lact_inv] at this
  have h2 : densF X (lact h x0) = densF X x0 := by
    funext z
    simp only [densF, dmin, GlobalTheory.Unfold.cpt_lact, gram_lact_iso X hh]
  simp only [muF, h1, h2]
