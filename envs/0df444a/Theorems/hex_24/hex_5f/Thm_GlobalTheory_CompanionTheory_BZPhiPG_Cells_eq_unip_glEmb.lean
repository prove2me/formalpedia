-- Prove2me | Theorems.hex_24.hex_5f.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Cells_eq_unip_glEmb
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Cells.eq_unip_glEmb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:25:01.047194+00:00
-- url     : https://prove2.me/theorems/245fcad2-5ffc-53f6-b8c7-8a481df26e7c
-- title:
--   Cells: eq unip gl Emb
-- statement:
--   The Cells construction uses the eq unip gl Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicDoubleCosetDecomposition.lean#L54-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicDoubleCosetDecomposition.lean#L54-L71

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Cells
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.Cells.eq_unip_glEmb {n : ℕ} (p : Mir k n) :
    (p : GL (Fin (n + 1)) k) =
      unip k n (Multiplicative.ofAdd fun r => ((p : GL (Fin (n + 1)) k) : Matrix _ _ k) (Fin.castSucc r) (Fin.last n)) *
        glEmb k n (mirabolicProjection k n p) := by sorry
