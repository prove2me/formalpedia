-- Prove2me | Theorems.hex_38.hex_54.Thm_TrulySubcubicAPSP_Corollary_five_ring_apsp
-- name    : TrulySubcubicAPSP.Corollary_five_ring_apsp
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T08:20:49.260561+00:00
-- url     : https://prove2.me/theorems/3854ca93-88cb-58ae-8cb4-4c571babba7f
-- title:
--   Corollary cor:five-ring-apsp — cyclic-factor deterministic APSP in O(n^{2.993441})
-- statement:
--   Use $c=10.67333763$, $\theta=0.0590858825$, $y=0.025178142$, $b=0.04368276$, $S=92277$, $R=100000$ with a cyclic coefficient ring $\mathbb Z[x]/(x^q-1)$ and a folded modulus. With $u=0.0403091404452$, $v=0.0033736195548$, $e=0.0839919004452$ and a certified minimum runtime saving above $0.0065597670136$, integer all-edges Exact Triangle, min-plus product and APSP run deterministically in $O(n^{2.993441})$. This improves on $2.993676$ by sharing band encodings across residue classes via a cyclic factor.
-- source:
--   https://github.com/shreshth-s/thin-matrix-results/blob/8a21eaae81599913dba562727e03a9b48c36a5b9/outputs/exponent-improvement.tex, Corollary cor:five-ring-apsp

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.Corollary_five_ring_apsp :
    TrulySubcubicAPSP.APSP.SolvedInTime 2.993441 := by
  sorry
