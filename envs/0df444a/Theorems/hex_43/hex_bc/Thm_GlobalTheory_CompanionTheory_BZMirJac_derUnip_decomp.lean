-- Prove2me | Theorems.hex_43.hex_bc.Thm_GlobalTheory_CompanionTheory_BZMirJac_derUnip_decomp
-- name    : GlobalTheory.CompanionTheory.BZMirJac.derUnip_decomp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:13:28.914313+00:00
-- url     : https://prove2.me/theorems/43bc590f-a97d-52aa-a536-84de31348b0e
-- title:
--   BZMir Jac: der Unip decomp
-- statement:
--   The BZMir Jac construction uses the der Unip decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerCharEqOneOfMemUnipRad.lean#L185-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerCharEqOneOfMemUnipRad.lean#L185-L226

import Mathlib
import Definitions.hex_dd.hex_db.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_RightWhit
import Definitions.hex_0f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZero
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_f9.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernel
import Definitions.hex_9f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerCharEqOneOfMemUnipRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirJac
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZMirJac.derUnip_decomp {n t N : ℕ} (h : n + t = N) (u : derUnip k N n) :
    ∃ u₁ : unipRad k (two (stdSum h)), ∃ a : rightUnip k n t,
      (u : GL (Fin N) k) = u₁ * emb₂ k (stdSum h) (a : GL (Fin n) k × GL (Fin t) k) := by sorry
