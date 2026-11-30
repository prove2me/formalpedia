-- Prove2me | Theorems.hex_39.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_isTan_conj
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeConj.isTan_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:57:29.722905+00:00
-- url     : https://prove2.me/theorems/39d11d89-e094-470b-b78e-017470d25b11
-- title:
--   Hodge Conj: is Tan conj
-- statement:
--   The Hodge Conj construction uses the is Tan conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductConjugate.lean#L322-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductConjugate.lean#L322-L335

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeConj

theorem GlobalTheory.CompanionTheory.Ar.HodgeConj.isTan_conj {X : Scheme.{0}} {G : Over X} [GrpObj G] {z : Sp ℂ ⟶ X} {v : epsAt z ⟶ G}
    {v' : epsAt (cc ≫ z) ⟶ G} (e : v'.left = spMap (dualMap (starRingEnd ℂ)) ≫ v.left) (h : IsTanAt G z v) :
    IsTanAt G (cc ≫ z) v' := by sorry
