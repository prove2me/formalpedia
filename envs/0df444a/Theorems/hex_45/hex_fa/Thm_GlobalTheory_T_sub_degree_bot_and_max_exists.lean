-- Prove2me | Theorems.hex_45.hex_fa.Thm_GlobalTheory_T_sub_degree_bot_and_max_exists
-- name    : GlobalTheory.T.sub_degree_bot_and_max_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:02:32.417749+00:00
-- url     : https://prove2.me/theorems/45fa4ccd-d716-5680-a5d9-55d3da0e9c9d
-- title:
--   T: sub degree bot and max exists
-- statement:
--   The T construction uses the sub degree bot and max exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SubDegreeBotAndMaxExistsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SubDegreeBotAndMaxExistsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeBotAndMaxExists
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_6f.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeBotAndMaxExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sub_degree_bot_and_max_exists : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (L : C.I → AddSubgroup V), IsBun C L → subDeg C L ⊥ = 0 ∧ ∃ W₀ : Submodule K V, ∀ W : Submodule K V, subDeg C L W ≤ subDeg C L W₀ := by sorry
