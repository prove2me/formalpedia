-- Prove2me | Theorems.hex_24.hex_cf.Thm_GlobalTheory_CompanionTheory_BZMirJac_derChar_emb
-- name    : GlobalTheory.CompanionTheory.BZMirJac.derChar_emb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:13:25.69813+00:00
-- url     : https://prove2.me/theorems/24cfd48e-f712-5f6b-afd1-87948eff05c5
-- title:
--   BZMir Jac: der Char emb
-- statement:
--   The BZMir Jac construction uses the der Char emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerCharEqOneOfMemUnipRad.lean#L245-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerCharEqOneOfMemUnipRad.lean#L245-L278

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZMirJac.derChar_emb {n t N : ℕ} (ψ : AddChar k Circle) (h : n + t = N) (a : rightUnip k n t) :
    derChar k ψ N n ⟨_, emb_mem_derUnip h a⟩ = rightWhit k ψ n t a := by sorry
