-- Prove2me | Theorems.hex_34.hex_98.Thm_GlobalTheory_LocDual_form_frame
-- name    : GlobalTheory.LocDual.form_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:32:36.640223+00:00
-- url     : https://prove2.me/theorems/34980853-4db5-5676-a263-61c66c8dfd3b
-- title:
--   Loc Dual: form frame
-- statement:
--   The Loc Dual construction uses the form frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualHermitianFlagAtComplexEmbedding.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualHermitianFlagAtComplexEmbedding.lean#L44-L50

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_e3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpSetBaseChange
import Definitions.hex_45.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MainTheorem
import Definitions.hex_dc.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualHermitianFlagAtComplexEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.LocDual
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.LocDual.form_frame {P K M : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (h : Pᴴ * K * P = M)
    (u v : Fin n → ℂ) : star (P⁻¹ *ᵥ u) ⬝ᵥ (M *ᵥ v) = star u ⬝ᵥ (K *ᵥ (P *ᵥ v)) := by sorry
