-- Prove2me | Theorems.hex_2b.hex_8f.Thm_GlobalTheory_CompanionTheory_DegPairingProof_locDetFin
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.locDetFin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:55:54.433169+00:00
-- url     : https://prove2.me/theorems/2b8f6463-e56b-5535-972d-ea0deacb0f36
-- title:
--   Deg Pairing Proof: loc Det Fin
-- statement:
--   The Deg Pairing Proof construction uses the loc Det Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L159-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L159-L169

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

theorem GlobalTheory.CompanionTheory.DegPairingProof.locDetFin (hM : MulF) {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) K) (hg : g.det ≠ 0) :
    Real.log ‖g.det‖ ≤ n * Real.posLog (sz g) := by sorry
