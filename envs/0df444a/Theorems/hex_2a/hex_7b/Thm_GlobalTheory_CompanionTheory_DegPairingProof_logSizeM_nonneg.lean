-- Prove2me | Theorems.hex_2a.hex_7b.Thm_GlobalTheory_CompanionTheory_DegPairingProof_logSizeM_nonneg
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.logSizeM_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:43:24.518405+00:00
-- url     : https://prove2.me/theorems/2a7baa6d-754d-58ad-8a6d-b108a52f16bb
-- title:
--   Deg Pairing Proof: log Size M nonneg
-- statement:
--   The Deg Pairing Proof construction uses the log Size M nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L321-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L321-L322

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.DegPairingProof.logSizeM_nonneg (g : Matrix (Fin n) (Fin n) (Ad E)) : 0 ≤ logSizeM g := by sorry
