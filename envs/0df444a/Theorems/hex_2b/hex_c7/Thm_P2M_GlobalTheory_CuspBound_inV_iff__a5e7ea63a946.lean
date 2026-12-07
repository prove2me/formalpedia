-- Prove2me | Theorems.hex_2b.hex_c7.Thm_P2M_GlobalTheory_CuspBound_inV_iff__a5e7ea63a946
-- name    : P2M_GlobalTheory_CuspBound_inV_iff__a5e7ea63a946
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:26:45.058983+00:00
-- url     : https://prove2.me/theorems/2bc77cf1-8ea3-5475-a041-921bc259a2b5
-- title:
--   P2 M Global Theory Cusp Bound in V iff  a5e7ea63a946: P2 M Global Theory Cusp Bound in V iff  a5e7ea63a946
-- statement:
--   The P2 M Global Theory Cusp Bound in V iff  a5e7ea63a946 construction uses the P2 M Global Theory Cusp Bound in V iff  a5e7ea63a946 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalSectionBoundedNonzeroMultiple.lean#L57-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalSectionBoundedNonzeroMultiple.lean#L57-L73

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_8c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFiniteIntegralChartCoverFlagSpace
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_3f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramedPointEvalNaturalWeightScaling
import Definitions.hex_23.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralChartCoverCuspFormNoPoleStatement
import Definitions.hex_63.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalSectionBoundedNonzeroMultiple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GoodPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspBound

theorem P2M_GlobalTheory_CuspBound_inV_iff__a5e7ea63a946 (T : CDVR) (x : T.Fr) : InV T x ↔ 0 ≤ vV T.V x := by sorry

alias «GlobalTheory».«CuspBound».«inV_iff'» := P2M_GlobalTheory_CuspBound_inV_iff__a5e7ea63a946
