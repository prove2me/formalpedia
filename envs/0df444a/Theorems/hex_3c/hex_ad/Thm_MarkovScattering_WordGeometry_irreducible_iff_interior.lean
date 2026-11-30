-- Prove2me | Theorems.hex_3c.hex_ad.Thm_MarkovScattering_WordGeometry_irreducible_iff_interior
-- name    : MarkovScattering.WordGeometry.irreducible_iff_interior
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T05:33:16.415823+00:00
-- url     : https://prove2.me/theorems/3cad79c0-787a-509d-8bed-3b6f677a669d
-- title:
--   The planar word chain is irreducible exactly in the positive interior
-- statement:
--   At any point in the closed region for positive interval weights and at least two gap labels, every word state can reach every other along positive transition probabilities exactly when all proper nonempty interval slacks are strictly positive.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/WordGeometry.lean#L342-L363

import Definitions.hex_59.hex_ca.Def_MarkovScatteringPlanar_WordGeometry
open scoped BigOperators
open MarkovScattering MarkovScattering.WordGeometry

theorem MarkovScattering.WordGeometry.irreducible_iff_interior {m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (c : Finset (Fin m) → K) (y : Fin m → K)
    (hm : 2 ≤ m) (hc : ∀ I ∈ intervalTerms Finset.univ, 0 < c I)
    (hR : InRegion c y) :
    (∀ w v, Relation.ReflTransGen
      (fun x z => 0 < WordChain.kernel (slack c y) (scale c) x z) w v) ↔
      InInterior c y := by sorry
