-- Prove2me | solution 1 for GlobalTheory.LineFinite.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:23:43.338847+00:00
-- url     : https://prove2.me/submissions/fa3eb9e8-684f-4e22-981e-6d107fd6aefe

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
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_c6.hex_49.Thm_GlobalTheory_KeyKa_EtBaseChange_valT_spMap
import Theorems.hex_ee.hex_7c.Thm_GlobalTheory_KeyKa_EtBaseChange_valT_via
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
variable {k K : Type} [Field k] [Field K] {x : KeyIn k} {x' : KeyIn K} {f : k →+* K} {φ : x'.P.A.left ⟶ x.P.A.left}
  {w : LB.Iso x'.P.L (x.P.L.pull φ)}
namespace GlobalTheory.LineFinite
theorem _root_.solution (z : Pt x) (z' : Pt x') (hz : z'.left ≫ φ = spMap f ≫ z.left) (c : x.P.L.ι) (c' : x'.P.L.ι)
    (h : ⊤ ≤ z.left ⁻¹ᵁ x.P.L.U c) (h' : ⊤ ≤ z'.left ⁻¹ᵁ x'.P.L.U c') (l : ℕ) :
    ∃ u : K, ∀ (s : RR x l) (s' : RR x' l), SecVia x' x φ w s' s →
      f (valT (T := k) z.left (x.P.L.U c) (s.f c)) = u * valT (T := K) z'.left (x'.P.L.U c') (s'.f c') := by
  have hφ : ⊤ ≤ (z'.left ≫ φ) ⁻¹ᵁ x.P.L.U c := fun p _ => by
    rw [hz]
    exact h (show spMap f p ∈ ⊤ from trivial)
  refine ⟨_, fun s s' hs => Eq.trans ?_ (EtBaseChange.valT_via (T := K) hs z'.left c c' hφ h')⟩
  exact ((congrArg (fun q => valT (T := K) q (x.P.L.U c) (s.f c)) hz).trans
    (EtBaseChange.valT_spMap f z.left h _)).symm
end GlobalTheory.LineFinite
