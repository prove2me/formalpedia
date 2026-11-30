-- Prove2me | solution 1 for GlobalTheory.LineFinite.mem_nonzeroLocus_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:04:16.242893+00:00
-- url     : https://prove2.me/submissions/1b73eb58-9b6e-4b1e-8caf-cb7b452b4c83

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_d4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TopologicalKrullDimLeOfFiniteCommonZeros
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_fe.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SectionsSeparatePointsAndTangents
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyIntegralOfIsIntegralOfIsAlgClosed
import Definitions.hex_35.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LinearMapCompEqOnSmulOfEq
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_83.hex_72.Thm_GlobalTheory_KeyKa_EtBaseChange_valT_eq
import Theorems.hex_90.hex_c0.Thm_GlobalTheory_nonzeroLocus_inf_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open TopologicalSpace
open GlobalTheory GlobalTheory.LineFinite
namespace GlobalTheory.LineFinite
theorem _root_.solution {K : Type} [Field K] {X : Scheme.{0}} {M : LB X} (s : LB.Sec M) (w : Sp K ⟶ X) (c : M.ι)
    (h : ⊤ ≤ w ⁻¹ᵁ M.U c) (q : Sp K) : w q ∈ Out.nonzeroLocus s ↔ valT w (M.U c) (s.f c) ≠ 0 := by
  have e₁ : w q ∈ Out.nonzeroLocus s ↔ w q ∈ X.basicOpen (s.f c) := by
    rw [← GlobalTheory.nonzeroLocus_inf_chart s c]
    exact ⟨fun h' => ⟨h', h (show q ∈ ⊤ from trivial)⟩, fun h' => h'.1⟩
  have e₂ := Scheme.basicOpen_appLE w ⊤ (M.U c) h (s.f c)
  rw [basicOpen_eq_of_affine', top_inf_eq] at e₂
  rw [e₁, EtBaseChange.valT_eq _ _ h]
  change q ∈ w ⁻¹ᵁ X.basicOpen (s.f c) ↔ _
  rw [← e₂]
  change EtBaseChange.valH w (M.U c) h (s.f c) ∉ q.asIdeal ↔ _
  rw [show q.asIdeal = ⊥ from congrArg PrimeSpectrum.asIdeal (Subsingleton.elim (α := PrimeSpectrum K) q ⊥), Ideal.mem_bot]
end GlobalTheory.LineFinite
