-- Prove2me | Theorems.hex_0a.hex_15.Thm_P2M_GlobalTheory_CompanionTheory_WedgeSupport_nF_nonneg__d785ac93ad22
-- name    : P2M_GlobalTheory_CompanionTheory_WedgeSupport_nF_nonneg__d785ac93ad22
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:10:20.843895+00:00
-- url     : https://prove2.me/theorems/0a1557b9-b360-50f0-8634-7c8087091653
-- title:
--   P2 M Global Theory Companion Theory Wedge Support n F nonneg  d785ac93ad22: P2 M Global Theory Companion Theory Wedge Support n F nonneg  d785ac93ad22
-- statement:
--   The P2 M Global Theory Companion Theory Wedge Support n F nonneg  d785ac93ad22 construction uses the P2 M Global Theory Companion Theory Wedge Support n F nonneg  d785ac93ad22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfSize.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportOfSize.lean#L10-L11

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_72.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WedgeSupport

theorem P2M_GlobalTheory_CompanionTheory_WedgeSupport_nF_nonneg__d785ac93ad22 {K ι κ : Type} [NormedField K] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ K) : 0 ≤ nF A := by sorry

alias «GlobalTheory».«CompanionTheory».«WedgeSupport».«nF_nonneg'» := P2M_GlobalTheory_CompanionTheory_WedgeSupport_nF_nonneg__d785ac93ad22
