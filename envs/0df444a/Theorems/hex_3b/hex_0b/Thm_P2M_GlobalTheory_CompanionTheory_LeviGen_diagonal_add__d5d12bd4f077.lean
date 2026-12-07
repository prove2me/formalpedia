-- Prove2me | Theorems.hex_3b.hex_0b.Thm_P2M_GlobalTheory_CompanionTheory_LeviGen_diagonal_add__d5d12bd4f077
-- name    : P2M_GlobalTheory_CompanionTheory_LeviGen_diagonal_add__d5d12bd4f077
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:20.592395+00:00
-- url     : https://prove2.me/theorems/3b0be9bf-54be-5747-8bf6-902ce977745c
-- title:
--   P2 M Global Theory Companion Theory Levi Gen diagonal add  d5d12bd4f077: P2 M Global Theory Companion Theory Levi Gen diagonal add  d5d12bd4f077
-- statement:
--   The P2 M Global Theory Companion Theory Levi Gen diagonal add  d5d12bd4f077 construction uses the P2 M Global Theory Companion Theory Levi Gen diagonal add  d5d12bd4f077 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L104-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L104-L104

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {s : A →+* A} {n r : ℕ} {J : Matrix (Fin n) (Fin n) A}
  {X Y : Matrix (Fin n) (Fin r) A}

theorem P2M_GlobalTheory_CompanionTheory_LeviGen_diagonal_add__d5d12bd4f077 (d e : Fin r → A) : diagonal (d + e) = diagonal d + diagonal e := by sorry

alias «GlobalTheory».«CompanionTheory».«LeviGen».«diagonal_add'» := P2M_GlobalTheory_CompanionTheory_LeviGen_diagonal_add__d5d12bd4f077
