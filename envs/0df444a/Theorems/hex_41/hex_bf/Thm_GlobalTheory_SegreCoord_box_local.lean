-- Prove2me | Theorems.hex_41.hex_bf.Thm_GlobalTheory_SegreCoord_box_local
-- name    : GlobalTheory.SegreCoord.box_local
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T11:54:48.023924+00:00
-- url     : https://prove2.me/theorems/41bfb562-4075-46c0-b4ae-8f1d1d8d2b93
-- title:
--   Segre Coord: box local
-- statement:
--   The Segre Coord construction uses the box local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSegreCoordinates.lean#L386-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSegreCoordinates.lean#L386-L394

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SegreCoord
variable {X : Scheme.{0}} {M : LB X} {σ : Type} {th : σ → M.Sec} {T T' : Type} [CommRing T] [CommRing T']
variable {R : Type} [CommRing R] (I : Ideal (MvPolynomial σ R))
variable {I} {s : X ⟶ Sp R} (H : ProjRep I s M th) {Y : Scheme.{0}} {p q : Y ⟶ X} (hP : IsPullback p q s s)
include H hP

theorem GlobalTheory.SegreCoord.box_local {β : R →+* T} {x : Sp T ⟶ Y} (hx : x ≫ p ≫ s = spMap β) {w : σ × σ → T}
    (hw : Loc (boxLB M p q) (boxTh th p q) x w) {j k : M.ι} (hj : ∀ y, (x ≫ p) y ∈ M.U j) (hk : ∀ y, (x ≫ q) y ∈ M.U k) :
    ∃ (v₁ v₂ : σ → T) (t : T), IsUnit t ∧ (∀ i, w i = t * (v₁ i.1 * v₂ i.2)) ∧
      (Loc M th (x ≫ p) v₁ ∧ Ideal.span (Set.range v₁) = ⊤ ∧ ∀ F ∈ I, MvPolynomial.eval₂ β v₁ F = 0) ∧
      (Loc M th (x ≫ q) v₂ ∧ Ideal.span (Set.range v₂) = ⊤ ∧ ∀ F ∈ I, MvPolynomial.eval₂ β v₂ F = 0) := by sorry
