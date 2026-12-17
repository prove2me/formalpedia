-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.Idemp.sec_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:21:48.015958+00:00
-- url     : https://prove2.me/submissions/8266450d-14c6-4f49-9b52-11230c3959c2

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHoldsStatement
import Definitions.hex_b7.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTorsionNoetherianChart
import Theorems.hex_59.hex_60.Thm_GlobalTheory_AbLaw_SecBC_Rep_sec_eq
import Theorems.hex_02.hex_03.Thm_GlobalTheory_ThetaFn_IsFnT_sec_eq
import Theorems.hex_55.hex_1b.Thm_GlobalTheory_UU_PullSec_sec_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.Idemp
theorem _root_.solution {A F : Type} [CommRing A] [Field F] (pq : A →+* F) (sc : F →+ A)
    (h1 : ∀ a, pq (sc a) = a) (h2 : ∀ u a, pq u = 0 → u * sc a = 0) (x : A) : sc (pq x) = sc 1 * x := by
  have hw : ∀ a, sc 1 * sc a = sc a := by
    intro a
    have := h2 (sc 1 - 1) a (by rw [map_sub, h1, map_one, sub_self])
    linear_combination this
  have hu := h2 (x - sc (pq x)) 1 (by rw [map_sub, h1, sub_self])
  rw [sub_mul, sub_eq_zero] at hu
  rw [mul_comm, hu, mul_comm, hw]
