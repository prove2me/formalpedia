-- Prove2me | Theorems.hex_21.hex_3a.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_emb_injective
-- name    : GlobalTheory.Survey.EmbeddingValuationsAnti.emb_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:42:28.98665+00:00
-- url     : https://prove2.me/theorems/213ac6de-be1a-5191-8432-46c4eeec5fa9
-- title:
--   Embedding Valuations Anti: emb injective
-- statement:
--   The Embedding Valuations Anti construction uses the emb injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/EmbeddingValuationsAnti.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/EmbeddingValuationsAnti.lean#L74-L78

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_EmbeddingValuationsAnti
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_93.Thm_Formalism_FrobeniusOrbits_OrbitSg_emb_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.EmbeddingValuationsAnti
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings GlobalTheory.HeightCounting

theorem GlobalTheory.Survey.EmbeddingValuationsAnti.emb_injective (D : D7) : Function.Injective D.host.emb := by sorry
