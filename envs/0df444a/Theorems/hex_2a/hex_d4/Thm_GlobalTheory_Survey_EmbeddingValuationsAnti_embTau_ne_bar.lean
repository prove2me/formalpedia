-- Prove2me | Theorems.hex_2a.hex_d4.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_embTau_ne_bar
-- name    : GlobalTheory.Survey.EmbeddingValuationsAnti.embTau_ne_bar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:21:26.596156+00:00
-- url     : https://prove2.me/theorems/2ad48594-91bb-52b8-b126-454d47259492
-- title:
--   Embedding Valuations Anti: emb Tau ne bar
-- statement:
--   The Embedding Valuations Anti construction uses the emb Tau ne bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/EmbeddingValuationsAnti.lean#L83-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/EmbeddingValuationsAnti.lean#L83-L101

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_EmbeddingValuationsAnti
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

theorem GlobalTheory.Survey.EmbeddingValuationsAnti.embTau_ne_bar (D : D7) (τ τ' : D.what₂.Tau) : embTauBar D τ ≠ GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings.embTau D τ' := by sorry
