-- Prove2me | Theorems.hex_0f.hex_aa.Thm_CityBCS_fischlin_complete
-- name    : CityBCS.fischlin_complete
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:32:36.546945+00:00
-- url     : https://prove2.me/theorems/0faaa45b-3f52-51e6-a2bf-03096f5ff408
-- title:
--   Completeness of the Fischlin transform
-- statement:
--   Let $S$ be a perfectly complete Σ-protocol with challenge set $\{0,\dots,m-1\}$ and let $(x,w)$ be in the relation. The honest Fischlin prover with $r$ repetitions computes first messages $\vec a$ from uniform coins and, in each repetition $i$, takes the least challenge $c$ with $H(x,\vec a,i,c,z_i(c))=0$, aborting if there is none. Over uniform coins and a uniformly random $H$ with range $\{0,\dots,B-1\}$, it aborts or its proof is rejected (with sum bound $S'$) with probability at most $r\,(1-1/B)^m$.
-- source:
--   M. Fischlin, Communication-Efficient Non-Interactive Proofs of Knowledge with Online Extractors, CRYPTO 2005, https://doi.org/10.1007/11535218_10 (completeness); Y. Kondi, a. shelat, Improved Straight-Line Extraction in the Random Oracle Model with Applications to Signature Aggregation, ASIACRYPT 2022, https://eprint.iacr.org/2022/393 (prover stopping at the first zero hash)

import Mathlib
import Definitions.hex_81.hex_7c.Def_CityBCS

namespace CityBCS

/-- **Completeness of the Fischlin transform.** For a perfectly complete Σ-protocol with
challenges `Fin m`, the honest prover (first zero-hash challenge per repetition) on a
true statement aborts or is rejected with probability at most `r·(1 − 1/B)^m`. -/
theorem fischlin_complete {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}
    (S : SigmaP X (Fin m)) [Fintype S.A] [Fintype S.Z] [DecidableEq S.A] [DecidableEq S.Z]
    (hc : S.Complete) (r B S' : ℕ) (x : X) (w : S.W) (hw : S.Rel x w) :
    fischlinCompErr S r B S' x w ≤ (r : ℝ) * (1 - 1 / (B : ℝ)) ^ m := by
  sorry

end CityBCS
