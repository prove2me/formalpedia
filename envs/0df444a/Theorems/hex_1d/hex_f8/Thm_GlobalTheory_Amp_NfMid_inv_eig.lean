-- Prove2me | Theorems.hex_1d.hex_f8.Thm_GlobalTheory_Amp_NfMid_inv_eig
-- name    : GlobalTheory.Amp.NfMid.inv_eig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:16:57.773939+00:00
-- url     : https://prove2.me/theorems/1df80b57-8279-56fb-8702-cbcf8ca08592
-- title:
--   Nf Mid: inv eig
-- statement:
--   The Nf Mid construction uses the inv eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L79-L83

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

theorem GlobalTheory.Amp.NfMid.inv_eig {g : Mat k r} (hg : g ∈ GG k r) {c : ℂ} (hc : c ≠ 0) {v w : Fin (2 * r + k + 1) → ℂ}
    (h : g *ᵥ v = c • w) : g⁻¹ *ᵥ w = c⁻¹ • v := by sorry
