-- Prove2me | Theorems.hex_04.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_exists_nonsplit
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.exists_nonsplit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:59:17.391801+00:00
-- url     : https://prove2.me/theorems/04fa4126-93cd-45fa-bc46-91399eac55cf
-- title:
--   Hodge Inh: exists nonsplit
-- statement:
--   The Hodge Inh construction uses the exists nonsplit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L627-L655
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L627-L655

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
attribute [local instance] cyc
attribute [local instance] cm

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.exists_nonsplit : ∃ 𝓗 : HodgeLat (ξ := CoordModel.gen (𝓞 Ki) Ki)
    (fun p => Submodule.span (regAt _ p) {(1 : Ki)}) (scal Ki (chi (RingHom.id Ki))) cj 1,
    (∃ p, ((1, 0) : Ki × Module.Dual Ki Ki) ∉ 𝓗.HL p ∧ ((1, 0) : Ki × Module.Dual Ki Ki) ∈ 𝓗.quot (RingHom.id Ki) p) ∧
      ∀ ϖ, 𝓗.DegZero (RingHom.id Ki) ϖ := by sorry
