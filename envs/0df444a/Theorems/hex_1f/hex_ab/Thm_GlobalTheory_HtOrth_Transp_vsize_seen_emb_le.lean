-- Prove2me | Theorems.hex_1f.hex_ab.Thm_GlobalTheory_HtOrth_Transp_vsize_seen_emb_le
-- name    : GlobalTheory.HtOrth.Transp.vsize_seen_emb_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:08:40.157031+00:00
-- url     : https://prove2.me/theorems/1fab3d7d-138a-5186-96fe-159ac5931f8b
-- title:
--   Transp: vsize seen emb le
-- statement:
--   The Transp construction uses the vsize seen emb le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicVectorSizeSeenOrthogonalSummandLe.lean#L173-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicVectorSizeSeenOrthogonalSummandLe.lean#L173-L202

import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicVectorSizeSeenOrthogonalSummandLe
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HtOrth GlobalTheory.HtOrth.Transp
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal

theorem GlobalTheory.HtOrth.Transp.vsize_seen_emb_le : ∀ (D : D7) (S A B : HSp D) (o : GlobalTheory.MixModel.OrthDec S A B), ∃ C : ℝ,
    ∀ (h : GA D A) (η : Fin A.rank → D.host.E),
      GlobalTheory.HtOrth.vsize (GlobalTheory.HtOrth.seen S (o.emb (h, 1)) (o.iA *ᵥ η)) ≤ C * GlobalTheory.HtOrth.vsize (GlobalTheory.HtOrth.seen A h η) := by sorry
