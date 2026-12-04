-- Prove2me | Theorems.hex_1b.hex_51.Thm_GlobalTheory_JSW_MirCinf_conj_colGL_unipB
-- name    : GlobalTheory.JSW.MirCinf.conj_colGL_unipB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:35:58.967477+00:00
-- url     : https://prove2.me/theorems/1b513b73-4155-52cf-b2ae-439df9b4982a
-- title:
--   Mir Cinf: conj col GL unip B
-- statement:
--   The Mir Cinf construction uses the conj col GL unip B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKernelOperatorRowFrequencyColumnTranslate.lean#L13-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKernelOperatorRowFrequencyColumnTranslate.lean#L13-L100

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

theorem GlobalTheory.JSW.MirCinf.conj_colGL_unipB {R : Type} [CommRing R] {n : ℕ} (ρ : Fin n) (hρ : (ρ : ℕ) + 1 < n) (g : GL (Fin n) R)
    (hg : ∀ i : Fin n, (ρ : ℕ) + 1 ≤ (i : ℕ) → (∀ j, j < i → (g : Matrix (Fin n) (Fin n) R) i j = 0) ∧
      (g : Matrix (Fin n) (Fin n) R) i i = 1)
    (hgi : ∀ i : Fin n, (ρ : ℕ) + 1 ≤ (i : ℕ) → (∀ j, j < i → ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j = 0) ∧
      ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i i = 1) (ξ : Fin n → R) :
    g * colGL (ρ + 1) ξ * g⁻¹ ∈ GlobalTheory.SmGL.unipB R (Fin n) ∧
      GlobalTheory.Whittaker.superDiag (g * colGL (ρ + 1) ξ * g⁻¹) =
        ∑ j, (if j ≤ ρ then (g : Matrix (Fin n) (Fin n) R) ρ j else 0) * ξ j := by sorry
