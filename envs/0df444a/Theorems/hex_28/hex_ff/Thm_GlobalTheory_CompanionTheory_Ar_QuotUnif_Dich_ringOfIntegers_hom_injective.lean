-- Prove2me | Theorems.hex_28.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_QuotUnif_Dich_ringOfIntegers_hom_injective
-- name    : GlobalTheory.CompanionTheory.Ar.QuotUnif.Dich.ringOfIntegers_hom_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:17:55.910182+00:00
-- url     : https://prove2.me/theorems/28ff266e-0b52-5542-976f-2fb72e6c42ef
-- title:
--   Dich: ring Of Integers hom injective
-- statement:
--   The Dich construction uses the ring Of Integers hom injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GoodPointOrConjugate.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GoodPointOrConjugate.lean#L9-L17

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_86.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodPointOrConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif GlobalTheory.CompanionTheory.Ar.QuotUnif.Dich

theorem GlobalTheory.CompanionTheory.Ar.QuotUnif.Dich.ringOfIntegers_hom_injective {F : Type} [Field F] [NumberField F] (r : 𝓞 F →+* ℂ) :
    Function.Injective r := by sorry
