-- Prove2me | Theorems.hex_31.hex_fd.Thm_GlobalTheory_CompanionTheory_ReorderRev_append_decomp
-- name    : GlobalTheory.CompanionTheory.ReorderRev.append_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:58:04.996571+00:00
-- url     : https://prove2.me/theorems/31fdb6ec-9043-5f95-b5f4-e6869cd665c4
-- title:
--   Reorder Rev: append decomp
-- statement:
--   The Reorder Rev construction uses the append decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReverseOrderedProductPermEquiv.lean#L89-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReverseOrderedProductPermEquiv.lean#L89-L127

import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_91.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquiv
import Definitions.hex_9f.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductPermEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReorderRev
variable {α : Type*} {h : ℕ}

theorem GlobalTheory.CompanionTheory.ReorderRev.append_decomp {p s : ℕ} (y : Fin (p + (2 + s)) → α) (i j : Fin (p + (2 + s))) (hp : (i : ℕ) = p)
    (hij : (j : ℕ) = i + 1) :
    y = Fin.append (fun t : Fin p => y (Fin.castAdd (2 + s) t))
      (Fin.append ![y i, y j] fun t : Fin s => y (Fin.natAdd p (Fin.natAdd 2 t))) ∧
    y ∘ Equiv.swap i j = Fin.append (fun t : Fin p => y (Fin.castAdd (2 + s) t))
      (Fin.append ![y j, y i] fun t : Fin s => y (Fin.natAdd p (Fin.natAdd 2 t))) := by sorry
