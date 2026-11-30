-- Prove2me | Theorems.hex_32.hex_07.Thm_P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpow_add__e3c0d6586b43
-- name    : P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpow_add__e3c0d6586b43
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:49:36.836759+00:00
-- url     : https://prove2.me/theorems/3207b644-0467-5419-956f-841691fe7b41
-- title:
--   P2 M Global Theory Companion Theory BZPhi PG Det PG dpow add  e3c0d6586b43: P2 M Global Theory Companion Theory BZPhi PG Det PG dpow add  e3c0d6586b43
-- statement:
--   The P2 M Global Theory Companion Theory BZPhi PG Det PG dpow add  e3c0d6586b43 construction uses the P2 M Global Theory Companion Theory BZPhi PG Det PG dpow add  e3c0d6586b43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusCharactersProductOne.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusCharactersProductOne.lean#L57-L59

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_f3.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusCharactersProductOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.DetPG
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpow_add__e3c0d6586b43 (n : ℕ) (s t : ℝ) : dpow (k := k) n (s + t) = dpow n s * dpow n t := by sorry

alias «GlobalTheory».«CompanionTheory».«BZPhiPG».«DetPG».«dpow_add'» := P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpow_add__e3c0d6586b43
