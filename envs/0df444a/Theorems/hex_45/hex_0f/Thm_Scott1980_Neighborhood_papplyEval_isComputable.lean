-- Prove2me | Theorems.hex_45.hex_0f.Thm_Scott1980_Neighborhood_papplyEval_isComputable
-- name    : Scott1980.Neighborhood.papplyEval_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:26:39.140765+00:00
-- url     : https://prove2.me/theorems/450f44b6-556e-5dfd-972c-60ad2e3eb6f5
-- title:
--   Neighborhood: papply Eval is Computable
-- statement:
--   **Exercise 7.21 (the computability half) — `papply` is computable when `eval` is.** Stated at the
--   level of the `ℙ𝒟`-codes of Proposition 7.10: given that `eval` is recursively enumerable on codes
--   (`heval` — this is Theorem 7.5's `evalMap_isComputable` transported through `funPresentation`), the
--   relation `papplyEval.rel (Y_Φc)(Y_Ac)(Y_Bc)` is recursively enumerable in `⟨Φc, Ac, Bc⟩`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise721.lean#L260-L270
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise721.lean#L260-L270

import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_fa.hex_c2.Def_Scott1980_Neighborhood_Exercise721
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β : Type*}

theorem Scott1980.Neighborhood.papplyEval_isComputable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β}
    (Pf : ComputablePresentation (funSpace V W)) (P : ComputablePresentation V)
    (Q : ComputablePresentation W)
    (heval : REPred (fun s => (eval V W).rel (Pf.X s.unpair.1)
      (P.X s.unpair.2.unpair.1) (Q.X s.unpair.2.unpair.2))) :
    REPred (fun w => (papplyEval V W).rel ((funSpace V W).Ypd Pf w.unpair.1)
      (V.Ypd P w.unpair.2.unpair.1) (W.Ypd Q w.unpair.2.unpair.2)) := by sorry
