-- Prove2me | Theorems.hex_37.hex_89.Thm_Formalism_GM_FockB_finPos_val
-- name    : Formalism.GM.FockB.finPos_val
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:21:04.673024+00:00
-- url     : https://prove2.me/theorems/3789ff8b-afa8-41a8-9706-1be53bcbc149
-- title:
--   Fock B: fin Pos val
-- statement:
--   The Fock B construction uses the fin Pos val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/FockBlocks.lean#L493-L494
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/FockBlocks.lean#L493-L494

import Definitions.hex_a0.hex_02.Def_Formalism_MahlerMeasure_LevelLattice
import Definitions.hex_1b.hex_6d.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_RemoveS
import Definitions.hex_2d.hex_b9.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_LevelDecomp
import Definitions.hex_3c.hex_93.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FockBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.FockB
open MvPolynomial Finset Formalism.GM.M
variable {N r : ℕ} {D : BlockData N}

theorem Formalism.GM.FockB.finPos_val {k : ℕ} (h : k ≤ N) : (finPos N k : ℕ) = k := by sorry
