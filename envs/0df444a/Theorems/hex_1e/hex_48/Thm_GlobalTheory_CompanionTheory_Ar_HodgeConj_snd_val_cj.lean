-- Prove2me | Theorems.hex_1e.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_HodgeConj_snd_val_cj
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeConj.snd_val_cj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:57:38.473156+00:00
-- url     : https://prove2.me/theorems/1e48f422-54f2-4b5d-a30b-1529f8ff082c
-- title:
--   Hodge Conj: snd val cj
-- statement:
--   The Hodge Conj construction uses the snd val cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductConjugate.lean#L293-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeInnerProductConjugate.lean#L293-L300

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
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.HodgeConj.snd_val_cj (v : epsR ℂ ⟶ A) (U : A.left.Opens) (h0 : ⊤ ≤ v.left ⁻¹ᵁ U)
    (hU : ⊤ ≤ (spMap (dualMap (starRingEnd ℂ)) ≫ v.left) ⁻¹ᵁ U) (f : Γ(A.left, U)) :
    TrivSqZeroExt.snd (show DualNumber ℂ from (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom.hom
        (((spMap (dualMap (starRingEnd ℂ)) ≫ v.left).appLE U ⊤ hU).hom f)) =
      starRingEnd ℂ (TrivSqZeroExt.snd (show DualNumber ℂ from
        (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom.hom ((v.left.appLE U ⊤ h0).hom f))) := by sorry
