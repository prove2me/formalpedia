-- Prove2me | Theorems.hex_16.hex_c5.Thm_P2M_PI_MirabolicIndex__card_mirab_5807049d95f2
-- name    : P2M_PI_MirabolicIndex__card_mirab_5807049d95f2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T04:56:47.564058+00:00
-- url     : https://prove2.me/theorems/16c5bf76-6d04-497b-86b0-28858fcd64ab
-- title:
--   P2 M PI Mirabolic Index  card mirab 5807049d95f2: P2 M PI Mirabolic Index  card mirab 5807049d95f2
-- statement:
--   The P2 M PI Mirabolic Index  card mirab 5807049d95f2 construction uses the P2 M PI Mirabolic Index  card mirab 5807049d95f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MirabolicIndex/RowMulOfMirab.lean#L138-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MirabolicIndex/RowMulOfMirab.lean#L138-L149

import Mathlib
import Definitions.hex_80.hex_20.Def_Formalism_PeriodIntegrals_MirabIndex
import Definitions.hex_2b.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirabolicIndex_RowMulOfMirab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.MirabolicIndex₂
open Finset Matrix PI.MirabIndex
variable {k : Type} [Field k] [Fintype k]

theorem P2M_PI_MirabolicIndex__card_mirab_5807049d95f2 (n : ℕ) :
    Nat.card {h : GL (Fin (n + 1)) k // IsMirab (h : Matrix (Fin (n + 1)) (Fin (n + 1)) k)} =
      Fintype.card k ^ ((n + 1) * n / 2) *
        ∏ i ∈ Finset.Ico 1 (n + 1), (Fintype.card k ^ i - 1) := by sorry

alias «PI».«MirabolicIndex₂».«card_mirab» := P2M_PI_MirabolicIndex__card_mirab_5807049d95f2
