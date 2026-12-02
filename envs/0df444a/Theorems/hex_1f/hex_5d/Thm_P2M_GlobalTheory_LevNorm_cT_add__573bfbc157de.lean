-- Prove2me | Theorems.hex_1f.hex_5d.Thm_P2M_GlobalTheory_LevNorm_cT_add__573bfbc157de
-- name    : P2M_GlobalTheory_LevNorm_cT_add__573bfbc157de
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:51:40.104054+00:00
-- url     : https://prove2.me/theorems/1f5d548f-9d78-4c6a-bb6a-467bc8679338
-- title:
--   P2 M Global Theory Lev Norm c T add  573bfbc157de: P2 M Global Theory Lev Norm c T add  573bfbc157de
-- statement:
--   The P2 M Global Theory Lev Norm c T add  573bfbc157de construction uses the P2 M Global Theory Lev Norm c T add  573bfbc157de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitaryIntegralOfSplitPlaceComponent.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitaryIntegralOfSplitPlaceComponent.lean#L23-L24

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_89.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitaryIntegralOfSplitPlaceComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.LevNorm
variable {R : Type} [CommRing R] {n : ℕ}

theorem P2M_GlobalTheory_LevNorm_cT_add__573bfbc157de (τ : R →+* R) (M N : Matrix (Fin n) (Fin n) R) : cT τ (M + N) = cT τ M + cT τ N := by sorry

alias «GlobalTheory».«LevNorm».«cT_add'» := P2M_GlobalTheory_LevNorm_cT_add__573bfbc157de
