-- Prove2me | Theorems.hex_02.hex_55.Thm_GlobalTheory_InertPackage_zero_eq_bg_iff
-- name    : GlobalTheory.InertPackage.zero_eq_bg_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:07:44.457649+00:00
-- url     : https://prove2.me/theorems/0255ef9b-049a-54e7-9aaf-a487a506f41e
-- title:
--   Inert Package: zero eq bg iff
-- statement:
--   The Inert Package construction uses the zero eq bg iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InertPrimeDepthDataExistsAtPointsProof.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InertPrimeDepthDataExistsAtPointsProof.lean#L32-L34

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsCanonGaugeMapFB
import Definitions.hex_48.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CmHostIdempotentTraceEqOne
import Definitions.hex_82.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SupplyExtend
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabellingInertFrobeniusNotConj
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RowDataSuppliedAtPairsOfPlacesStatement
import Definitions.hex_d4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEmbeddingsIntegralAndDistinctModMaximal
import Definitions.hex_ea.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsClosedCompleteFieldOverPlace
import Definitions.hex_3e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIdempotentFrobeniusOrbitUnramified
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RestDegAdd
import Definitions.hex_d1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeDepthDataExistsAtPointsProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.InertPackage

theorem GlobalTheory.InertPackage.zero_eq_bg_iff {d : ℕ} [NeZero d] (s : ZMod d) : (0 : Fin 2) = RF.bg s ↔ Even s.val := by sorry
