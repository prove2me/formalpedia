-- Prove2me | Theorems.hex_33.hex_d1.Thm_DensityHalesJewett_endpointFamily_intersection_dense
-- name    : DensityHalesJewett.endpointFamily_intersection_dense
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:51:59.637029+00:00
-- url     : https://prove2.me/theorems/33d1222b-c1a9-4d1f-bcc0-c94a2196fbe7
-- title:
--   Density Hales Jewett: endpoint Family intersection dense
-- statement:
--   Complete restricted-alphabet parameter lines inject into the intersection of the endpoint
--   families, giving the required density lower bound.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L135-L216
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L135-L216

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett

theorem DensityHalesJewett.endpointFamily_intersection_dense {k m n : ℕ} (hk : 2 ≤ k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    {δ : ℝ} (hδ₀ : 0 < δ)
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (hrestricted : ((restrictedParameterWords k m).dens : ℝ) ≤ 1 / 2)
    (hlines : Parameters.θ k δ / 2 ≤
      ((Finset.univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
        ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ)) :
    Parameters.θ k δ / 4 ≤
      ((IsInsensitive.intersection (endpointFamily A V)).dens : ℝ) := by sorry
