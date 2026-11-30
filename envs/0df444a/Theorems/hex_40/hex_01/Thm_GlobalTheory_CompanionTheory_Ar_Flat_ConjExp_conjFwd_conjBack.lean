-- Prove2me | Theorems.hex_40.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ConjExp_conjFwd_conjBack
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ConjExp.conjFwd_conjBack
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:46:04.381437+00:00
-- url     : https://prove2.me/theorems/40015f87-32af-42c4-8800-ed101a1002cd
-- title:
--   Conj Exp: conj Fwd conj Back
-- statement:
--   The Conj Exp construction uses the conj Fwd conj Back property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FamilyExponentialConjugate.lean#L159-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FamilyExponentialConjugate.lean#L159-L161

import Mathlib
import Definitions.hex_b0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentiableOnStarStar
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_62.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExponentialConjugate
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ConjExp
open Filter Topology GlobalTheory.CompanionTheory.Ar.Flat.Conj
local notation "κ" => spMap (starRingEnd ℂ)
local notation "δ" => spMap (dualMap (starRingEnd ℂ))
variable {R : Type} [CommRing R] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.ConjExp.conjFwd_conjBack (ψ : (Fin n → ℂ) → (R →+* ℂ)) (b : Fin n → ℂ) :
    conjFwd ψ b ≫ conjBack ψ b = 𝟙 _ := by sorry
