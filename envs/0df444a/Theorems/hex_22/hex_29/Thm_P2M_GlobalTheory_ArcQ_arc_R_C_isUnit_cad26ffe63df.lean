-- Prove2me | Theorems.hex_22.hex_29.Thm_P2M_GlobalTheory_ArcQ_arc_R_C_isUnit_cad26ffe63df
-- name    : P2M_GlobalTheory_ArcQ_arc_R_C_isUnit_cad26ffe63df
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:16.047008+00:00
-- url     : https://prove2.me/theorems/2229481a-9626-585e-9980-e7c31a935920
-- title:
--   P2 M Global Theory Arc Q arc R C is Unit cad26ffe63df: P2 M Global Theory Arc Q arc R C is Unit cad26ffe63df
-- statement:
--   The P2 M Global Theory Arc Q arc R C is Unit cad26ffe63df construction uses the P2 M Global Theory Arc Q arc R C is Unit cad26ffe63df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsLiftOpen.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsLiftOpen.lean#L41-L48

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_22.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsArcFr
import Definitions.hex_8b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterRingOverDVRPolynomialDenominators
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLiftOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcQ
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem P2M_GlobalTheory_ArcQ_arc_R_C_isUnit_cad26ffe63df (Dw : Datum H) (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
    (hϖ : Irreducible ϖ) {v : V} (hv : v ≠ 0) : IsUnit (arcιR Dw V ϖ (PowerSeries.C v)) := by sorry

alias «GlobalTheory».«ArcQ».«arcιR_C_isUnit» := P2M_GlobalTheory_ArcQ_arc_R_C_isUnit_cad26ffe63df
