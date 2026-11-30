-- Prove2me | Theorems.hex_35.hex_a1.Thm_GlobalTheory_T_jacquetKernel_eigenvector_eq_zero_of_const_character
-- name    : GlobalTheory.T.jacquetKernel_eigenvector_eq_zero_of_const_character
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:15:35.884172+00:00
-- url     : https://prove2.me/theorems/35a11b6f-17f9-55b5-a478-10d67ec39082
-- title:
--   T: jacquet Kernel eigenvector eq zero of const character
-- statement:
--   The T construction uses the jacquet Kernel eigenvector eq zero of const character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JacquetKernelEigenvectorEqZeroOfConstCharacterStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JacquetKernelEigenvectorEqZeroOfConstCharacterStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ec.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacquetKernelEigenvectorEqZeroOfConstCharacter
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_7a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacquetKernelEigenvectorEqZeroOfConstCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacquetKernel_eigenvector_eq_zero_of_const_character : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (χ : kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → IsSmoothChar χ → ∀ v ∈ twKer π (unipB k (Fin n)) 1, IsEig π (grp fun _ => χ) (theta fun _ => χ) v → v = 0 := by sorry
