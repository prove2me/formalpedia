-- Prove2me | Theorems.hex_36.hex_2a.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_count_hom
-- name    : PositivityTheory.Xgn.KernelRankAlgebraic.count_hom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:38:28.765351+00:00
-- url     : https://prove2.me/theorems/362a143e-ca2b-4208-ae37-ba0772efb718
-- title:
--   Kernel Rank Algebraic: count hom
-- statement:
--   The Kernel Rank Algebraic construction uses the count hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L286-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L286-L305

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelRankAlgebraic
open scoped TensorProduct

theorem PositivityTheory.Xgn.KernelRankAlgebraic.count_hom {F k : Type} [Field F] [Finite F] [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (φ : F →+* k) :
    Finite (F →+* k) ∧ Nat.card F = p ^ Nat.card (F →+* k) := by sorry
