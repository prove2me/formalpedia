-- Prove2me | Theorems.hex_11.hex_5a.Thm_GlobalTheory_Poinc_OrbTrace_exists_invariant
-- name    : GlobalTheory.Poinc.OrbTrace.exists_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:55:10.522292+00:00
-- url     : https://prove2.me/theorems/115a1e7a-b7ee-5a29-8b0e-9fc10a11220d
-- title:
--   Orb Trace: exists invariant
-- statement:
--   The Orb Trace construction uses the exists invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApproxOrbitSumsOfGaloisClassSums.lean#L17-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApproxOrbitSumsOfGaloisClassSums.lean#L17-L88

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_0f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonal
import Definitions.hex_d8.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_FinitePosDefFormSublevel
import Definitions.hex_0c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSums
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_37.hex_0d.Thm_GlobalTheory_TorusQuotientGlue_exists_invariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.OrbTrace
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem GlobalTheory.Poinc.OrbTrace.exists_invariant [Finite (B ≃ₐ[A] B)] (𝔷 : Ideal B) (hz : 𝔷.IsMaximal) (E : ℕ) (F : B)
    (hF : ∀ σ : B ≃ₐ[A] B, 𝔷.comap σ = 𝔷 → σ F = F) :
    ∃ f : B, (∀ σ : B ≃ₐ[A] B, σ f = f) ∧ f - F ∈ 𝔷 ^ E := by sorry
