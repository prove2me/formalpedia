-- Prove2me | Theorems.hex_47.hex_9f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_conj_entry_1c280ea9ae61
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_conj_entry_1c280ea9ae61
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:48.769723+00:00
-- url     : https://prove2.me/theorems/479f0bd4-9447-56f4-bd10-7fd6bcc5c0d9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Conj Adapted conj entry 1c280ea9ae61: P2 M Global Theory Companion Theory Hypotheses  Conj Adapted conj entry 1c280ea9ae61
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Conj Adapted conj entry 1c280ea9ae61 construction uses the P2 M Global Theory Companion Theory Hypotheses  Conj Adapted conj entry 1c280ea9ae61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConjugatedMatrixUnitEntries.lean#L222-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConjugatedMatrixUnitEntries.lean#L222-L233

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConjugatedMatrixUnitEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConjAdapted
variable {n m : ℕ} {H P : Matrix (Fin n) (Fin n) ℂ} {Xc Yc : Matrix (Fin n) (Fin m) ℂ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_conj_entry_1c280ea9ae61 (H P : Matrix (Fin n) (Fin n) ℂ) (p q a b : Fin n) :
    (P⁻¹ * (-(H⁻¹ * (P * Matrix.single p q 1 * P⁻¹)ᴴ * H)) * P : Matrix (Fin n) (Fin n) ℂ) a b =
      -((P⁻¹ * H⁻¹ * (P⁻¹)ᴴ) a q * (Pᴴ * H * P) p b) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConjAdapted».«conj_entry» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_conj_entry_1c280ea9ae61
