-- Prove2me | Theorems.hex_15.hex_89.Thm_GlobalTheory_CompRat_Inertia_fibre_coord
-- name    : GlobalTheory.CompRat.Inertia.fibre_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:48:32.038005+00:00
-- url     : https://prove2.me/theorems/158994a9-15d2-5f6a-bcd3-a85a864ab426
-- title:
--   Inertia: fibre coord
-- statement:
--   The Inertia construction uses the fibre coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsGrpPullbackOfLattice.lean#L16-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsGrpPullbackOfLattice.lean#L16-L43

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_ef.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmHostRootComplexEqPmSqrt
import Definitions.hex_2e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultiplierIffExistsHom
import Definitions.hex_d3.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsGrpPullbackOfLattice
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompRat GlobalTheory.CompRat.Inertia
open GlobalTheory.WeierstrassCurve GlobalTheory.UnifCoord GlobalTheory.PeriodicWeierstrass PeriodPair GlobalTheory.CompRat.Weber

theorem GlobalTheory.CompRat.Inertia.fibre_coord (W : WeierstrassCurve ℂ) (hb : W.b₂ = 0) {P₀ : Out.PolAV (Sp ℂ)} {ψ₀ : P₀.A.left ⟶ scheme W}
    [IsIso ψ₀] (hψ₀ : ψ₀ ≫ toSpec W = P₀.A.hom) (he : eSec P₀.A ≫ ψ₀ = zero W) {v : epsR ℂ ⟶ P₀.A}
    (hvt : IsTangent v) {h : IsUnimodularSol (W.map (algebraMap ℂ (DualNumber ℂ))) ![DualNumber.eps, -1, 0]}
    (hv : v.left ≫ ψ₀ = ptHom W (algebraMap ℂ (DualNumber ℂ)) ![DualNumber.eps, -1, 0] h) (f : ℂ →+* ℂ)
    (PC : Out.PolAV (Sp ℂ)) (hg1 : PC.g = 1) (u : HolUnif PC.A PC.L PC.g) (hu : IsThetaUnif u)
    {ψ : PC.A.left ⟶ P₀.A.left} (hψ : IsGrpPullback PC.A P₀.A (spMap f) ψ) :
    ∃ (w : Fin PC.g → ℂ) (L' : PeriodPair), w ≠ 0 ∧ (∀ z, z ∈ L'.lattice ↔ z • w ∈ u.Λ) ∧
      f W.c₄ = 12 * L'.g₂ ∧ f W.c₆ = 216 * L'.g₃ ∧
      ∀ z : ℂ, ∃ (P : Fin 3 → ℂ) (hP : IsUnimodularSol (W.map f) P),
        (u.ex (z • w)).left ≫ ψ ≫ ψ₀ = ptHom W f P hP ∧ (P 2 = 0 ↔ z ∈ L'.lattice) ∧
          (P 2 ≠ 0 → ℘[L'] z * P 2 = P 0) := by sorry
