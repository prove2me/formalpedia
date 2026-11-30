-- Prove2me | Theorems.hex_31.hex_45.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Cells_mem_HPG_of
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Cells.mem_HPG_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:24:41.356241+00:00
-- url     : https://prove2.me/theorems/31454926-13b3-5b4e-98e7-6520ccdf4727
-- title:
--   Cells: mem HPG of
-- statement:
--   The Cells construction uses the mem HPG of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicDoubleCosetDecomposition.lean#L100-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicDoubleCosetDecomposition.lean#L100-L121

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.Cells.mem_HPG_of {I T : ℕ} (g : Mir k (I + T))
    (h : ∀ (x : Fin T) (y : Fin I), (g : GL (Fin (I + T + 1)) k).val
        (Fin.castSucc (⟨I + x, by omega⟩ : Fin (I + T))) (Fin.castSucc (⟨y, by omega⟩ : Fin (I + T))) = 0)
    (h' : ∀ x : Fin T, (g : GL (Fin (I + T + 1)) k).val
        (Fin.castSucc (⟨I + x, by omega⟩ : Fin (I + T))) (Fin.last (I + T)) = 0) :
    g ∈ HPG k I T := by sorry
