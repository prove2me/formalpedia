-- Prove2me | Theorems.hex_44.hex_38.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CMTypeEmbeddings_hcSigma_int
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings.hcSigma_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:09:56.184853+00:00
-- url     : https://prove2.me/theorems/4438324f-8dce-58d7-b5f9-d5040ba333c3
-- title:
--   CMType Embeddings: hc Sigma int
-- statement:
--   The CMType Embeddings construction uses the hc Sigma int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/CMTypeEmbeddings.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/CMTypeEmbeddings.lean#L38-L45

import Mathlib
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host NumberField IsDedekindDomain

theorem GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings.hcSigma_int {R : Ranks} (P : HCParam R) : ∀ z ∈ hcSigma P, ∃ n : ℤ, z = (n : ℂ) := by sorry
