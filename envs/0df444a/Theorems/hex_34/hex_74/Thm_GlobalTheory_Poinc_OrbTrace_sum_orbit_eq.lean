-- Prove2me | Theorems.hex_34.hex_74.Thm_GlobalTheory_Poinc_OrbTrace_sum_orbit_eq
-- name    : GlobalTheory.Poinc.OrbTrace.sum_orbit_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:45:16.193973+00:00
-- url     : https://prove2.me/theorems/34743d54-d6c6-5d25-8bc2-0e2d425736bd
-- title:
--   Orb Trace: sum orbit eq
-- statement:
--   The Orb Trace construction uses the sum orbit eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApproxOrbitSumsOfGaloisClassSums.lean#L313-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApproxOrbitSumsOfGaloisClassSums.lean#L313-L349

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_0f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonal
import Definitions.hex_d8.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_FinitePosDefFormSublevel
import Definitions.hex_0c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSums
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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
variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {N : ℕ}
variable {O : Type} [CommRing O] [Module O X] [Module O X'] {N₁ : ℕ}
open Classical

theorem GlobalTheory.Poinc.OrbTrace.sum_orbit_eq [Module.Free ℤ X] [Module.Finite ℤ X] {m s : ℕ} {K : Type} [CommRing K] {a : Fin m × Fin s → X}
    (C : Finset (Fin m × Fin s → X))
    (hC1 : ∀ c ∈ C, c ∈ orbit O N₁ N LinearMap.id a) (hC2 : ∀ c ∈ C, ∀ c' ∈ C, (∀ i, CongMod N (c i) (c' i)) → c = c')
    (hC3 : ∀ μ ∈ orbit O N₁ N LinearMap.id a, ∃ c ∈ C, ∀ i, CongMod N (c i) (μ i)) (k : X →ₗ[ℤ] X')
    (hk : IsUnimodMod O N k) (T : Finset (Fin s → X')) (S : Finset (Fin m × Fin s → X'))
    (hS : ∀ μ, μ ∈ S ↔ μ ∈ orbit O N₁ N k a ∧ ∀ i, (fun u => μ (i, u)) ∈ T) (t : Fin m → (Fin s → X') → K) :
    ∑ μ ∈ S, ∏ i, t i (fun u => μ (i, u)) =
      ∑ c ∈ C, ∏ i, ∑ ν ∈ T.filter (fun ν => ∀ u, CongMod N (ν u) (k (c (i, u)))), t i ν := by sorry
