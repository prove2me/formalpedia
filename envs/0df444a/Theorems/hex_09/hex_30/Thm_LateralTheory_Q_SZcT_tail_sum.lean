-- Prove2me | Theorems.hex_09.hex_30.Thm_LateralTheory_Q_SZcT_tail_sum
-- name    : LateralTheory.Q.SZcT.tail_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:41:02.782133+00:00
-- url     : https://prove2.me/theorems/09308b72-201c-53ca-8f5a-b0d1d3f8bc04
-- title:
--   SZc T: tail sum
-- statement:
--   The SZc T construction uses the tail sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SZcTPf.lean#L61-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SZcTPf.lean#L61-L76

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.Q LateralTheory.Q.SZcT
open UpperTheory.V.ZK

theorem LateralTheory.Q.SZcT.tail_sum (q : ℕ) [NeZero q] (e : ℕ) :
    (∑ j : Fin (e + 1) → ZMod q, Finsupp.single (fun i : Fin (2 * e + 1) => wd e j i.succ) 1 :
      Ch (ZMod q) (Cq q) (2 * e + 1)) = 0 := by sorry
