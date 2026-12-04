-- Prove2me | Theorems.hex_44.hex_43.Thm_GlobalTheory_JSW_MirCinf_whitInf_colGL_levSet
-- name    : GlobalTheory.JSW.MirCinf.whitInf_colGL_levSet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:34:25.453308+00:00
-- url     : https://prove2.me/theorems/44431fd5-2ab3-584f-80b5-5fa7f09f83db
-- title:
--   Mir Cinf: whit Inf col GL lev Set
-- statement:
--   The Mir Cinf construction uses the whit Inf col GL lev Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKernelOperatorRowFrequencyColumnTranslate.lean#L104-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKernelOperatorRowFrequencyColumnTranslate.lean#L104-L113

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_54.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKerOpRowFreqColGL
import Definitions.hex_63.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroup
import Definitions.hex_b1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanRapidKernelOperatorFinsetSum
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelOperatorRowFrequencyColumnTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.JSW.MirCinf.whitInf_colGL_levSet (ρ : Fin n) (hρ : (ρ : ℕ) + 1 < n) (W : GL (Fin n) (Cinf E) → ℂ) (hW : IsWhitInf W)
    (g : GL (Fin n) (Cinf E)) (hg : g ∈ levSetInf E n (ρ + 1)) (ξ : Fin n → Cinf E) (h : GL (Fin n) (Cinf E)) :
    W (g * (colGL (ρ + 1) ξ * h)) =
      (𝐞 (-∑ w, 2 * ((∑ j, rowCutInf ρ (g : Matrix (Fin n) (Fin n) (Cinf E)) j * ξ j) w).re) : ℂ) * W (g * h) := by sorry
