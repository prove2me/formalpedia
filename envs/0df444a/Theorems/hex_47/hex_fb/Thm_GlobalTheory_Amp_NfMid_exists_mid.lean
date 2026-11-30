-- Prove2me | Theorems.hex_47.hex_fb.Thm_GlobalTheory_Amp_NfMid_exists_mid
-- name    : GlobalTheory.Amp.NfMid.exists_mid
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:37:25.572629+00:00
-- url     : https://prove2.me/theorems/47fb8c78-53dd-434e-84f2-931711b4ff0a
-- title:
--   Nf Mid: exists mid
-- statement:
--   The Nf Mid construction uses the exists mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L249-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L249-L277

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NfMid
variable {k r : ℕ}
variable {j : ℕ} {hj : j ≤ r} {β : Fin r → ℕ} {c : ℂ} {z z' : Fin (2 * r + k + 1) → ℂ} {g : Mat k r}

theorem GlobalTheory.Amp.NfMid.exists_mid (hg : g ∈ GG k r) (hW : ∀ w, inWb k r w → inWb k r (g *ᵥ w)) :
    ∃ m ∈ UH (Hb k), ∀ w, inWb k r w → g *ᵥ w = mEmb k r m *ᵥ w := by sorry
