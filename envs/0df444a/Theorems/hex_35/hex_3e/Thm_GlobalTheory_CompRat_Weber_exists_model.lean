-- Prove2me | Theorems.hex_35.hex_3e.Thm_GlobalTheory_CompRat_Weber_exists_model
-- name    : GlobalTheory.CompRat.Weber.exists_model
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:48:34.774496+00:00
-- url     : https://prove2.me/theorems/353ef06a-fd51-5e0a-b13c-f053c871030e
-- title:
--   Weber: exists model
-- statement:
--   The Weber construction uses the exists model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CmHostRootComplexEqPmSqrt.lean#L236-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CmHostRootComplexEqPmSqrt.lean#L236-L289

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_b4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsWeierstrassCoordinatesOnLine
import Definitions.hex_fa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolarisedAbelianSchemeLieBasisInvariants
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_80.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_OverHomEqIffForallIsAlgClosedAlgebra
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_ef.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmHostRootComplexEqPmSqrt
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompRat GlobalTheory.CompRat.Weber
open GlobalTheory.WeierstrassCurve GlobalTheory.UnifCoord GlobalTheory.PeriodicWeierstrass Filter Topology PeriodPair

theorem GlobalTheory.CompRat.Weber.exists_model (R : Type) [CommRing R] (f : R →+* ℂ) (W : WeierstrassCurve R) (hΔ : IsUnit W.Δ)
    (hb : W.b₂ = 0) (L : PeriodPair) (lam : ℂ) (hlam : lam ≠ 0) (h4 : f W.c₄ = 12 * (lam ^ 2 * L.g₂))
    (h6 : f W.c₆ = 216 * (lam ^ 3 * L.g₃)) :
    ∃ (P₀ : Out.PolAV (Sp R)) (PC : Out.PolAV (Sp ℂ)) (ψ : PC.A.left ⟶ P₀.A.left) (ψ₀ : P₀.A.left ⟶ scheme W)
      (u : HolUnif PC.A PC.L PC.g) (c : ℂ), PC.g = 1 ∧ IsGrpPullback PC.A P₀.A (spMap f) ψ ∧ IsThetaUnif u ∧
      c ≠ 0 ∧ (∀ z, z ∈ u.Λ ↔ ∃ l ∈ L.lattice, z = fun _ => c * l) ∧
      ∀ z : ℂ, ∃ (P : Fin 3 → ℂ) (hP : IsUnimodularSol (W.map f) P),
        (u.ex fun _ => c * z).left ≫ ψ ≫ ψ₀ = ptHom W f P hP ∧ (P 2 = 0 ↔ z ∈ L.lattice) ∧
          (P 2 ≠ 0 → lam * ℘[L] z * P 2 = P 0) := by sorry
