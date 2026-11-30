-- Prove2me | Theorems.hex_38.hex_38.Thm_GlobalTheory_CompanionTheory_RgGu_rank_twJacquet_prodIrr_le_one
-- name    : GlobalTheory.CompanionTheory.RgGu.rank_twJacquet_prodIrr_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:08:47.369298+00:00
-- url     : https://prove2.me/theorems/3838cea9-bae1-535e-b9a2-2c718348186f
-- title:
--   Rg Gu: rank tw Jacquet prod Irr le one
-- statement:
--   The Rg Gu construction uses the rank tw Jacquet prod Irr le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerRankProductLeOne.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerRankProductLeOne.lean#L21-L29

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_a1.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorProductRankLeOneStatement
import Definitions.hex_69.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankProductLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgGu

theorem GlobalTheory.CompanionTheory.RgGu.rank_twJacquet_prodIrr_le_one : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], GlobalTheory.BZMir.Leib.WhitHeredity k → GlobalTheory.BZSeg.WhitRankIrr k →
    ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (h N : ℕ) (x : Fin h → IrrGL k)
      (hd : ∑ a, (x a).1 = N),
      Module.rank ℂ (TwJacquet (prodIrr x hd) (unipB k (Fin N)) (whitChar ψ N)) ≤ 1 := by sorry
