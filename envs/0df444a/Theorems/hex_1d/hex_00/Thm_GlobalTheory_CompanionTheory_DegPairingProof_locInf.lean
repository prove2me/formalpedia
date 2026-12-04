-- Prove2me | Theorems.hex_1d.hex_00.Thm_GlobalTheory_CompanionTheory_DegPairingProof_locInf
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.locInf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:55:58.061919+00:00
-- url     : https://prove2.me/theorems/1d0000ab-a7fc-5a4e-8464-dab8327e8e3a
-- title:
--   Deg Pairing Proof: loc Inf
-- statement:
--   The Deg Pairing Proof construction uses the loc Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L36-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L36-L75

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

theorem GlobalTheory.CompanionTheory.DegPairingProof.locInf (hW : WedgeI) (hM : MulI) (hP : PairI) {n a b : ℕ} (V : Matrix (Fin n) (Fin a) ℂ)
    (U : Matrix (Fin n) (Fin b) ℂ) (D : Matrix (Fin n) (Fin n) ℂ)
    (h1 : Vᴴ * D * V = 0) (h2 : Vᴴ * D * U = 0) (h3 : Uᴴ * D * V = 0)
    (hV : nI V ≠ 0) (hVU : nI (fromCols V U) ≠ 0) (hc : (Uᴴ * D * U).det ≠ 0) :
    Real.log (‖(Uᴴ * D * U).det‖ ^ 2) ≤
      b * (Real.posLog ((n : ℝ) * n) + Real.posLog (sz D ^ 2)) +
        2 * (Real.log (nI (fromCols V U)) - Real.log (nI V)) := by sorry
