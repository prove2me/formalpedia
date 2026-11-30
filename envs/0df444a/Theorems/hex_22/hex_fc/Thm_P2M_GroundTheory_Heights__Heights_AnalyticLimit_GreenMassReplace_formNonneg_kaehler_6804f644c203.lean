-- Prove2me | Theorems.hex_22.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_formNonneg_kaehler_6804f644c203
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_formNonneg_kaehler_6804f644c203
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:35.325135+00:00
-- url     : https://prove2.me/theorems/22fc84db-d0b2-5625-b713-b110d8e03dfe
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace form Nonneg kaehler 6804f644c203: P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace form Nonneg kaehler 6804f6
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace form Nonneg kaehler 6804f644c203 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace form Nonneg kaehler 6804f644c203 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassReplace.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassReplace.lean#L29-L31

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_51.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassReplace
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_92.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplaceKappa
import Definitions.hex_d4.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplace
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm (levi levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable logNormSec)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassReplace

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_formNonneg_kaehler_6804f644c203 {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
    (Om : KaehlerForm A) (V : Set X) : FormNonneg A V Om.pot := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«GreenMassReplace».«formNonneg_kaehler» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_formNonneg_kaehler_6804f644c203
