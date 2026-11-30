-- Prove2me | Theorems.hex_2a.hex_ba.Thm_GlobalTheory_CompanionTheory_BZMirStep_glEmbMat_castSucc_last
-- name    : GlobalTheory.CompanionTheory.BZMirStep.glEmbMat_castSucc_last
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:39:50.452502+00:00
-- url     : https://prove2.me/theorems/2aba5c81-f124-5567-9057-7950b3cfe128
-- title:
--   BZMir Step: gl Emb Mat cast Succ last
-- statement:
--   The BZMir Step construction uses the gl Emb Mat cast Succ last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean#L92-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetPhiMinusEquiv.lean#L92-L94

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_0f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZero
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirStep
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZMirStep.glEmbMat_castSucc_last (N : ℕ) (A : Matrix (Fin N) (Fin N) k) (i : Fin N) :
    glEmbMat k N A (Fin.castSucc i) (Fin.last N) = 0 := by sorry
