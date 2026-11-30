-- Prove2me | Theorems.hex_48.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_LieStalk_HeightOne_isDVR_of_ringKrullDim_eq_one
-- name    : GlobalTheory.CompanionTheory.Ar.LieStalk.HeightOne.isDVR_of_ringKrullDim_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:10:50.65216+00:00
-- url     : https://prove2.me/theorems/48b1f2da-e26d-583a-9e55-001baaeb8d7b
-- title:
--   Height One: is DVR of ring Krull Dim eq one
-- statement:
--   The Height One construction uses the is DVR of ring Krull Dim eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightOnePrimeDvrStalk.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightOnePrimeDvrStalk.lean#L9-L21

import Mathlib
import Definitions.hex_96.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecStalkSpecializesComp
import Definitions.hex_e3.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightOnePrimeDvrStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieStalk
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieStalk GlobalTheory.CompanionTheory.Ar.LieStalk.HeightOne

theorem GlobalTheory.CompanionTheory.Ar.LieStalk.HeightOne.isDVR_of_ringKrullDim_eq_one (B : Type*) [CommRing B] [IsDomain B] [IsLocalRing B] [IsNoetherianRing B]
    [IsIntegrallyClosed B] (h : ringKrullDim B = 1) : IsDiscreteValuationRing B := by sorry
