-- Prove2me | Theorems.hex_08.hex_7a.Thm_GlobalTheory_Amp_UEmb_uEmb_mid
-- name    : GlobalTheory.Amp.UEmb.uEmb_mid
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:22:46.901298+00:00
-- url     : https://prove2.me/theorems/087ab53f-102c-5457-9df7-85c6d9fd5d6b
-- title:
--   UEmb: u Emb mid
-- statement:
--   The UEmb construction uses the u Emb mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicLeviEmbeddingHomomorphismProperties.lean#L318-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicLeviEmbeddingHomomorphismProperties.lean#L318-L325

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.UEmb
variable {k r : ℕ} (u : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (m n : Fin (k + 1))

theorem GlobalTheory.Amp.UEmb.uEmb_mid (w : Fin (2 * r + k + 1) → ℂ) (hw : inWb k r w) : uEmb k r u *ᵥ w = w := by sorry
