-- Prove2me | Theorems.hex_47.hex_3a.Thm_GlobalTheory_ArcQ_FrAgree_pmaps_of_genRelR
-- name    : GlobalTheory.ArcQ.FrAgree.pmaps_of_genRelR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:53:58.170334+00:00
-- url     : https://prove2.me/theorems/473aba59-8b59-57a7-b783-065330b45915
-- title:
--   Fr Agree: pmaps of gen Rel R
-- statement:
--   The Fr Agree construction uses the pmaps of gen Rel R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingThick.lean#L64-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingThick.lean#L64-L91

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_70.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOfStatement
import Definitions.hex_9e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingThick
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
variable {B B' B₀ Y Y' : Scheme.{0}} {M : LB B} {M' : LB B'} {M₀ : LB B₀} {K : Type} [Fintype K] {ε : K → ℤ}
  {Φ : B ⟶ B'} {φ' : B' ⟶ B₀} {w' : LB.Iso M' (M₀.pull φ')} {w₁ : LB.Iso M (M'.pull Φ)}
  {w : LB.Iso M (M₀.pull (Φ ≫ φ'))}

theorem GlobalTheory.ArcQ.FrAgree.pmaps_of_genRelR (T : Tri w' w₁ w) (hw : PGen w) (hM : M.IsLB) (hM₀ : M₀.IsLB) {ψ : K → (Y ⟶ B)}
    {ψ' : K → (Y' ⟶ B')} (h : Y ⟶ Y') (hc : ∀ k, ψ k ≫ Φ = h ≫ ψ' k) (t : LB.Gen (LB.LinComb M ψ ε)) (ht : t.IsGen)
    (t' : LB.Gen (LB.LinComb M' ψ' ε))
    (H : ∀ (A : Type) [CommRing A] [IsLocalRing A] (v : Sp A ⟶ Y) (pt₀ : K → (Sp A ⟶ B₀))
      (t₀ : LB.Gen (LB.LinComb M₀ pt₀ ε)), t₀.IsGen → GenRelR w (LB.pullGen _ _ _ t v) t₀ →
      GenRelR w' (LB.pullGen _ _ _ t' (v ≫ h)) t₀) : PMaps w₁ ψ ψ' ε t t' h := by sorry
