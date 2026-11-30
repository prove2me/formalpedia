-- Prove2me | Theorems.hex_3e.hex_53.Thm_CompanionTheory_D_gk_RF_mahler_compactness_of
-- name    : CompanionTheory.D.gk.RF.mahler_compactness_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:28:02.967143+00:00
-- url     : https://prove2.me/theorems/3e532933-1859-53b5-a97e-ffeceb4bcc60
-- title:
--   RF: mahler compactness of
-- statement:
--   The RF construction uses the mahler compactness of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/HeightBoundSetup.lean#L146-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/HeightBoundSetup.lean#L146-L312

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Topology
open scoped ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S PE

theorem CompanionTheory.D.gk.RF.mahler_compactness_of : Transp → GamSub → Mahler := by sorry
