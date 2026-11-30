-- Prove2me | Theorems.hex_37.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_HostAut_hostAut_refl_s
-- name    : GlobalTheory.CompanionTheory.Ar.HostAut.hostAut_refl_s
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:56:57.874784+00:00
-- url     : https://prove2.me/theorems/37ba6acf-f8ca-527f-8ea5-d002045d45c4
-- title:
--   Host Aut: host Aut refl s
-- statement:
--   The Host Aut construction uses the host Aut refl s property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MapDomainRelationLiftCommutingSquare.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MapDomainRelationLiftCommutingSquare.lean#L18-L19

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_a5.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MapDomainRelationLiftCommutingSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.HostAut.hostAut_refl_s (a : 𝓞 E) : (HostAut.refl H).s a = a := by sorry
