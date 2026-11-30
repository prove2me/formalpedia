-- Prove2me | Theorems.hex_08.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ConjExp_mem_per_famExpOfConj
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ConjExp.mem_per_famExpOfConj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:46:46.888283+00:00
-- url     : https://prove2.me/theorems/08fd54df-b933-5127-9488-c89ed62b66ac
-- title:
--   Conj Exp: mem per fam Exp Of Conj
-- statement:
--   The Conj Exp construction uses the mem per fam Exp Of Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FamilyExponentialConjugate.lean#L272-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FamilyExponentialConjugate.lean#L272-L286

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
variable {G : Over (Sp R)} [GrpObj G] {g : ℕ} {M : LieModel G (𝟙 (Sp R)) (Fin g → R)} {ρ : ℝ}
  {ψ : (Fin n → ℂ) → (R →+* ℂ)}
variable (e' : Flat.FamExp G M (Metric.ball 0 ρ) (conjPts ψ))

theorem GlobalTheory.CompanionTheory.Ar.Flat.ConjExp.mem_per_famExpOfConj (b : Fin n → ℂ) (p : Fin g → ℂ) :
    p ∈ (famExpOfConj e').per b ↔ star p ∈ e'.per (star b) := by sorry
