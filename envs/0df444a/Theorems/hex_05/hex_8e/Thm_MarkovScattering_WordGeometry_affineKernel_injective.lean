-- Prove2me | Theorems.hex_05.hex_8e.Thm_MarkovScattering_WordGeometry_affineKernel_injective
-- name    : MarkovScattering.WordGeometry.affineKernel_injective
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:47:59.94513+00:00
-- url     : https://prove2.me/theorems/058edf03-fad5-41cf-9c09-460b6ad4b4e5
-- title:
--   The transition matrix determines every kinematic coordinate
-- statement:
--   For at least two gap labels and positive scale, one-letter erasure probabilities recover all adjacent coordinates, so the affine map is injective.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/WordAffineSlice.lean#L73

import Definitions.hex_d5.hex_11.Def_MarkovScattering_AffineWordKernel
open scoped BigOperators
open MarkovScattering MarkovScattering.WordGeometry MarkovScattering.WordChain

theorem MarkovScattering.WordGeometry.affineKernel_injective {m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (c : Finset (Fin m) → K) (hm : 2 ≤ m)
    (hC : 0 < scale c) : Function.Injective (affineKernel c) := by sorry
