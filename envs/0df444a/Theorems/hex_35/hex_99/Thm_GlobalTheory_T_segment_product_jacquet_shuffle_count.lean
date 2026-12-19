-- Prove2me | Theorems.hex_35.hex_99.Thm_GlobalTheory_T_segment_product_jacquet_shuffle_count
-- name    : GlobalTheory.T.segment_product_jacquet_shuffle_count
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:56:27.332217+00:00
-- url     : https://prove2.me/theorems/359910ec-990c-5a11-a002-05dcf9ea44e3
-- title:
--   T: segment product jacquet shuffle count
-- statement:
--   The T construction uses the segment product jacquet shuffle count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentProductJacquetShuffleCountStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentProductJacquetShuffleCountStatement.lean#L8-L9

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductJacquetShuffleCount
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_b7.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductJacquetShuffleCountStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.segment_product_jacquet_shuffle_count : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → LSegJacquet k → ∀ {h N : ℕ} (Γ : Fin h → Segment k) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N), (∀ i, IsLSeg (Γ i) (x i).rep) → ∀ W : List (IrrGL k), (∀ w ∈ W, w.IsCusp) → jmL W (prodIrr x hd) = (shuffleCount W (fun i => decWord (Γ i)) : ℕ∞) := by sorry
