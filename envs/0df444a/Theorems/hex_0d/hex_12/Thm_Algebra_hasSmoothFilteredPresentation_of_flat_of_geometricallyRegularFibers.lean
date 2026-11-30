-- Prove2me | Theorems.hex_0d.hex_12.Thm_Algebra_hasSmoothFilteredPresentation_of_flat_of_geometricallyRegularFibers
-- name    : Algebra.hasSmoothFilteredPresentation_of_flat_of_geometricallyRegularFibers
-- status  : Open
-- author  : @tomasz
-- created : 2026-11-28T11:49:37.440732+00:00
-- url     : https://prove2.me/theorems/0d12c759-0045-5ae3-8ee4-05dd083498f8
-- title:
--   A regular homomorphism of Noetherian rings is a filtered colimit of smooth algebras
-- statement:
--   A flat algebra map between Noetherian rings with geometrically regular fibers presents its target as a filtered colimit of smooth algebras over its source.
-- source:
--   Stacks Project, Theorem 16.12.1 (07GC), https://stacks.math.columbia.edu/tag/07GC.

import Definitions.hex_53.hex_d8.Def_Algebra_RegularSmoothFilteredPresentation
import Mathlib.RingTheory.Flat.Basic

set_option autoImplicit false
universe u

theorem Algebra.hasSmoothFilteredPresentation_of_flat_of_geometricallyRegularFibers
    (R C : Type u) [CommRing R] [CommRing C] [IsNoetherianRing R] [IsNoetherianRing C]
    [Algebra R C] (_ : Module.Flat R C) (_ : PhilipponSmoothFilteredPresentation.HasGeometricallyRegularFibers R C) :
    PhilipponSmoothFilteredPresentation.HasSmoothFilteredPresentation R C := by sorry
