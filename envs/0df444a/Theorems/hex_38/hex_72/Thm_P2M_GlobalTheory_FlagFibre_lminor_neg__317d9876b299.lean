-- Prove2me | Theorems.hex_38.hex_72.Thm_P2M_GlobalTheory_FlagFibre_lminor_neg__317d9876b299
-- name    : P2M_GlobalTheory_FlagFibre_lminor_neg__317d9876b299
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:34:46.372488+00:00
-- url     : https://prove2.me/theorems/38727060-a77a-5feb-bcac-a091e7ecdc84
-- title:
--   P2 M Global Theory Flag Fibre lminor neg  317d9876b299: P2 M Global Theory Flag Fibre lminor neg  317d9876b299
-- statement:
--   The P2 M Global Theory Flag Fibre lminor neg  317d9876b299 construction uses the P2 M Global Theory Flag Fibre lminor neg  317d9876b299 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LeadingMinorSignsOverBoundedFlagDomain.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LeadingMinorSignsOverBoundedFlagDomain.lean#L14-L17

import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorBlockDecomposition
import Definitions.hex_66.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorSignsOverBoundedFlagDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.FlagFibre

theorem P2M_GlobalTheory_FlagFibre_lminor_neg__317d9876b299 {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (k : Fin (m + 1)) :
    lminor (-M) k = (-1) ^ (k : ℕ) * lminor M k := by sorry

alias «GlobalTheory».«FlagFibre».«lminor_neg'» := P2M_GlobalTheory_FlagFibre_lminor_neg__317d9876b299
