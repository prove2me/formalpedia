-- Prove2me | Theorems.hex_3f.hex_87.Thm_GlobalTheory_ArcBdd_pnorm_unitFr
-- name    : GlobalTheory.ArcBdd.pnorm_unitFr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:53:56.283824+00:00
-- url     : https://prove2.me/theorems/3f879cf1-4e37-5345-bbd5-6c1ff6160b2d
-- title:
--   Arc Bdd: pnorm unit Fr
-- statement:
--   The Arc Bdd construction uses the pnorm unit Fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormValuesBoundedOnHolomorphicArc.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormValuesBoundedOnHolomorphicArc.lean#L29-L36

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_5e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnitGramFrameBorelChange
import Definitions.hex_3f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramedPointEvalNaturalWeightScaling
import Definitions.hex_f5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PointwiseNormSectionEqFlagDomainNorm
import Definitions.hex_96.hex_66.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PointwiseNormBddAboveISupEqCuspFormSupNorm
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_UnitFramesGeneratorRatioModulusOne
import Definitions.hex_c0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CabsDiagEqOne
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormDiagTangentUnitFrameHolomorphicArcLeStatement
import Definitions.hex_d4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArcGeneratorRatioBoundedUnitFrameStatement
import Definitions.hex_e1.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormValuesBoundedOnHolomorphicArc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.ArcBdd

theorem GlobalTheory.ArcBdd.pnorm_unitFr {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) (la : Wt X.Ψ r)
    (P : Frame X.Ψ r → ℂ) (x : Frame X.Ψ r) (hx : GlobalTheory.FrameNorm.IsUnitFr X x) :
    X.pnorm la P x = ‖P x‖ := by sorry
