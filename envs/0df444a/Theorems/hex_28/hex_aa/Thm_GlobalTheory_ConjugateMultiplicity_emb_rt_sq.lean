-- Prove2me | Theorems.hex_28.hex_aa.Thm_GlobalTheory_ConjugateMultiplicity_emb_rt_sq
-- name    : GlobalTheory.ConjugateMultiplicity.emb_rt_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:29:07.482005+00:00
-- url     : https://prove2.me/theorems/28aada16-9ac9-52ae-a385-6b4af9f6c5b0
-- title:
--   Conjugate Multiplicity: emb rt sq
-- statement:
--   The Conjugate Multiplicity construction uses the emb rt sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EmbRtSq.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EmbRtSq.lean#L27-L32

import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_5e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbRtSq
import Theorems.hex_6e.hex_bd.Thm_GlobalTheory_OneSpace_emb_rt_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.ConjugateMultiplicity
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]

theorem GlobalTheory.ConjugateMultiplicity.emb_rt_sq (H : Host E) (τ : E →+* ℂ) : (τ (H.rt : E)) ^ 2 = H.rt0 ^ 2 := by sorry
