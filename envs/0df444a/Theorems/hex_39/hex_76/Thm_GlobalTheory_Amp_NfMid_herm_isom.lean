-- Prove2me | Theorems.hex_39.hex_76.Thm_GlobalTheory_Amp_NfMid_herm_isom
-- name    : GlobalTheory.Amp.NfMid.herm_isom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:19:13.613791+00:00
-- url     : https://prove2.me/theorems/39768446-87dd-4e33-a7fa-4196992eea13
-- title:
--   Nf Mid: herm isom
-- statement:
--   The Nf Mid construction uses the herm isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormFlagZeroMiddleInverseMinorOrthogonal.lean#L63-L67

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

theorem GlobalTheory.Amp.NfMid.herm_isom {ι : Type} [Fintype ι] [DecidableEq ι] {H g : Matrix ι ι ℂ} (hg : g ∈ UH H) (v w : ι → ℂ) :
    herm H (g *ᵥ v) (g *ᵥ w) = herm H v w := by sorry
