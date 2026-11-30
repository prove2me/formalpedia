-- Prove2me | Theorems.hex_37.hex_62.Thm_O3_anchorPrefixMethod_anchor_run_of_runAnchor
-- name    : O3.anchorPrefixMethod_anchor_run_of_runAnchor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:32:17.0278+00:00
-- url     : https://prove2.me/theorems/37629f0f-47a0-404a-8903-18dceaac421e
-- title:
--   O3: anchor Prefix Method anchor run of run Anchor
-- statement:
--   Full nontrivial prefix equivalence in the proof-level-to-causal direction.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L275-L302
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage12AAnchorMachine.lean#L275-L302

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
set_option autoImplicit true
open O3

theorem O3.anchorPrefixMethod_anchor_run_of_runAnchor (oracle : PairOracle d)
    (input : MethodInput d)
    (hlarge : input.eps < lpNorm (conjugateExponent input.p)
      (oracle.gradient input.x0))
    {anchorFuel : ℕ} {ar : AnchorResult d}
    (hrun : runAnchor oracle
      (anchorPrefixConfig input (oracle.value input.x0)
        (oracle.gradient input.x0)
        (lpNorm (conjugateExponent input.p) (oracle.gradient input.x0)))
      anchorFuel 0 [] = some ar) :
    (anchorPrefixMethod d).run oracle input (anchorFuel + 2) =
      some
        { returned := ar.acceptedPoint
          queries := [oracle.observe input.x0] ++ ar.observations } := by sorry
