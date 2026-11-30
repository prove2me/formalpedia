-- Prove2me | Theorems.hex_3d.hex_cc.Thm_O3_anchorPrefixMethod_early_exact
-- name    : O3.anchorPrefixMethod_early_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:31:32.726864+00:00
-- url     : https://prove2.me/theorems/3dccc0a7-fb4b-4cc4-946a-85a9bc1f5759
-- title:
--   O3: anchor Prefix Method early exact
-- statement:
--   The O3 construction uses the anchor Prefix Method early exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L88-L107
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L88-L107

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
set_option autoImplicit true
open O3

theorem O3.anchorPrefixMethod_early_exact (oracle : PairOracle d)
    (input : MethodInput d)
    (hsmall : lpNorm (conjugateExponent input.p)
      (oracle.gradient input.x0) ≤ input.eps) :
    ∃ result,
      (anchorPrefixMethod d).run oracle input 2 = some result ∧
      result.returned = input.x0 ∧
      result.queries = [oracle.observe input.x0] ∧
      result.callCount = 1 ∧
      TraceExact oracle result.queries ∧
      result.returnedWasQueried := by sorry
