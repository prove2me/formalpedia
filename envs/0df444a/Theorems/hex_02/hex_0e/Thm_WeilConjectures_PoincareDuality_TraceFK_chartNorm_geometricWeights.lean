-- Prove2me | Theorems.hex_02.hex_0e.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_geometricWeights
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNorm_geometricWeights
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:57.028734+00:00
-- url     : https://prove2.me/theorems/020e7cda-367b-5e80-b302-ee67cba3ed3e
-- title:
--   The norm of an Artinian algebra over an algebraically closed field
-- statement:
--   For $B$ finite over an algebraically closed field $K$ and $x\in B$, $N_{B/K}(x)=\prod_\beta\beta(x)^{w(\beta)}$ over the $K$-points $\beta$ of $B$, with weight the length of the local ring.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
variable {K B : Type*} [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B]
  [Module.Finite K B]

theorem WeilConjectures.PoincareDuality.TraceFK.chartNorm_geometricWeights (x : B) :
    let : IsArtinianRing B := IsArtinianRing.of_finite K B
    let : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
    let : Fintype (B →ₐ[K] K) := Fintype.ofEquiv (PrimeSpectrum B) (pointPrimeEquiv K B).symm
    Algebra.norm K x = ∏ β : B →ₐ[K] K, β x ^ pointWeight β := by sorry
