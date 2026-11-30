-- Prove2me | Theorems.hex_05.hex_b9.Thm_GlobalTheory_RadCov_finrank_span_image_ringHom
-- name    : GlobalTheory.RadCov.finrank_span_image_ringHom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:26:36.636266+00:00
-- url     : https://prove2.me/theorems/05b99f30-3905-5b44-ace9-51352f9b7d64
-- title:
--   Rad Cov: finrank span image ring Hom
-- statement:
--   The Rad Cov construction uses the finrank span image ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ComplexFlagAtEmbeddingFrameFinrankAndLowers.lean#L68-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ComplexFlagAtEmbeddingFrameFinrankAndLowers.lean#L68-L95

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_e6.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexFlagAtEmbeddingFrameFinrankAndLowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.RadCov

theorem GlobalTheory.RadCov.finrank_span_image_ringHom {E : Type} [Field E] {n : ℕ} (φ : E →+* ℂ)
    (s : Set (Fin n → E)) :
    Module.finrank ℂ (Submodule.span ℂ ((fun (y : Fin n → E) l => φ (y l)) '' s))
      = Module.finrank E (Submodule.span E s) := by sorry
