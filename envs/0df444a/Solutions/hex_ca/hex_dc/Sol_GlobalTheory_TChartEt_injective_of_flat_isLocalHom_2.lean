-- Prove2me | solution 2 for GlobalTheory.TChartEt.injective_of_flat_isLocalHom
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T05:21:30.04873+00:00
-- url     : https://prove2.me/submissions/2a1b6bc6-077b-4cd2-88dd-286c5d0576c9

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open scoped CategoryTheory.Obj

theorem solution {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) (hf : f.Flat) [hl : IsLocalHom f] : Function.Injective f := by
  algebraize [f]
  haveI : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective A B
