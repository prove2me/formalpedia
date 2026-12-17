-- Prove2me | Theorems.hex_0b.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_SeqPure_seqHyp_of_mod
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqPure.seqHyp_of_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:48:24.723366+00:00
-- url     : https://prove2.me/theorems/0b8cf7dc-11aa-5c4c-b9f4-6144821952d1
-- title:
--   Seq Pure: seq Hyp of mod
-- statement:
--   The Seq Pure construction uses the seq Hyp of mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeChartDualRankBound.lean#L30-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeChartDualRankBound.lean#L30-L77

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_af.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartDualActionStatement
import Definitions.hex_9f.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeCmTypeWeight
import Definitions.hex_68.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeChartDualRankBound
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqPure
open Module GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.Flat
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqPure.seqHyp_of_mod (R : Subalgebra o Ω) {r s n : ℕ}
    {W : AddSubgroup (Fin r → Ω)} {om : AddSubgroup (Fin s → Ω)}
    {i : (Fin r → Ω) →ₗ[Ω] (Fin n → Ω)} {q : (Fin n → Ω) →ₗ[Ω] (Fin s → Ω)} {w u P : Ω}
    (hw : w ∈ R) (hu : u ∈ R) (hP : P = w * u)
    (hWs : ∀ t ∈ R, ∀ a ∈ W, t • a ∈ W) (hos : ∀ t ∈ R, ∀ z ∈ om, t • z ∈ om)
    (h1 : ∀ a ∈ W, i a ∈ stdLat R (Fin n)) (h2 : ∀ b ∈ stdLat R (Fin n), q b ∈ om)
    (Rt : (Fin n → Ω) →ₗ[Ω] (Fin r → Ω)) (hRt : ∀ x ∈ stdLat R (Fin n), Rt x ∈ W)
    (h3 : ∀ a ∈ W, ∃ a' ∈ W, Rt (i a) = a + P • a')
    (h4 : ∀ a ∈ W, ∃ y ∈ om, q (i a) = P • y)
    (h5 : ∀ b ∈ stdLat R (Fin n), ∀ y ∈ om, q b = P • y →
      ∃ a ∈ W, ∃ x ∈ stdLat R (Fin n), b = i a + P • x)
    (h6 : ∀ z ∈ om, ∃ b ∈ stdLat R (Fin n), ∃ y ∈ om, z = q b + P • y) :
    SeqHyp R w W om i q := by sorry
