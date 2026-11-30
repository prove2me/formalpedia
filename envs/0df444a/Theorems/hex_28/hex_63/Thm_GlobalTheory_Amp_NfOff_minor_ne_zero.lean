-- Prove2me | Theorems.hex_28.hex_63.Thm_GlobalTheory_Amp_NfOff_minor_ne_zero
-- name    : GlobalTheory.Amp.NfOff.minor_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:36:20.420438+00:00
-- url     : https://prove2.me/theorems/286333a4-31c8-57ee-a606-cbe2262e4220
-- title:
--   Nf Off: minor ne zero
-- statement:
--   The Nf Off construction uses the minor ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OffBlockEntriesBoundedNormalFormPairOfFlags.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OffBlockEntriesBoundedNormalFormPairOfFlags.lean#L21-L29

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_48.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedDualVectorPairingBoundedMajorant
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_89.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OffBlockEntriesBoundedNormalFormPairOfFlags
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.NfComp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NfOff

theorem GlobalTheory.Amp.NfOff.minor_ne_zero {r l : ℕ} (hl : l ≤ r) (Z : Matrix (Fin r) (Fin r) ℂ) (hZ : Z.det ≠ 0)
    (h : ∀ i : Fin r, ¬ i.val < l → ∀ j : Fin r, j.val < l → Z i j = 0) :
    (Z.submatrix (Fin.castLE hl) (Fin.castLE hl)).det ≠ 0 := by sorry
