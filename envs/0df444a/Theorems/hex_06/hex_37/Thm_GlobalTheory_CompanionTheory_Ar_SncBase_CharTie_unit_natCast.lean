-- Prove2me | Theorems.hex_06.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_CharTie_unit_natCast
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.CharTie.unit_natCast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:05:24.452973+00:00
-- url     : https://prove2.me/theorems/06374153-1c96-5b5e-a446-dbde9c20b68b
-- title:
--   Char Tie: unit nat Cast
-- statement:
--   The Char Tie construction uses the unit nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CharZeroIffNonzeroUnits.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CharZeroIffNonzeroUnits.lean#L16-L17

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_50.hex_e0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GenericMap
import Definitions.hex_33.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharZeroIffNonzeroUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.CharTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {q : Cpt ξ}

theorem GlobalTheory.CompanionTheory.Ar.SncBase.CharTie.unit_natCast (h : Char0 ξ q) (n : ℕ) (hn : n ≠ 0) : unitAt ξ q (n : Ω) := by sorry
