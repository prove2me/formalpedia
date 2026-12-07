-- Prove2me | Theorems.hex_13.hex_45.Thm_Ad3_K_LC_crdc_temperate
-- name    : Ad3.K.LC.crdc_temperate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:19.69529+00:00
-- url     : https://prove2.me/theorems/13457e44-1afd-515d-ad01-b2a930ed8266
-- title:
--   LC: crdc temperate
-- statement:
--   The LC construction uses the crdc temperate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/LocallyConstantMajorants/CrdcTemperate.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/LocallyConstantMajorants/CrdcTemperate.lean#L25-L31

import Definitions.hex_cd.hex_e8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_StSmooth
import Definitions.hex_ae.hex_a9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_CrdcTemperate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix LineDeriv
open Ad3 Ad3.K Ad3.K.LC

theorem Ad3.K.LC.crdc_temperate (r : Fin 2) (i : Fin 3) : (crdc r i).HasTemperateGrowth := by sorry
