-- Prove2me | solution 1 for GlobalTheory.KeyKa.GenericZeros.sum_valT_via
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:07:04.117176+00:00
-- url     : https://prove2.me/submissions/122503f1-4065-44a5-85e0-a92504b6dd88

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_fe.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SectionsSeparatePointsAndTangents
import Definitions.hex_2d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DetNeZeroOfGenericLinearFormsVanish
import Definitions.hex_3c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FiniteOfIsClosedSingleton
import Definitions.hex_5c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrdegEqOfLocallyIsStandardSmoothOfRelativeDimens
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversally
import Theorems.hex_54.hex_a8.Thm_GlobalTheory_KeyKa_GenericZeros_valT_cst
import Theorems.hex_83.hex_72.Thm_GlobalTheory_KeyKa_EtBaseChange_valT_eq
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
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.GenericZeros
open EtBaseChange
namespace GlobalTheory.KeyKa.GenericZeros
theorem _root_.solution {k K T : Type} [CommRing k] [CommRing K] [CommRing T] {x : KeyIn k} {x' : KeyIn K}
    {φ : x'.P.A.left ⟶ x.P.A.left} {w : LB.Iso x'.P.L (x.P.L.pull φ)} {n N : ℕ} {b : Fin N → RR x n}
    {b' : Fin N → RR x' n} (hb : ∀ j, SecVia x' x φ w (b' j) (b j)) (p : Sp T ⟶ x'.P.A.left) (a : K →+* T)
    (hp : p ≫ x'.P.A.hom = spMap a) (c : x.P.L.ι) (c' : x'.P.L.ι) (h : ⊤ ≤ (p ≫ φ) ⁻¹ᵁ x.P.L.U c)
    (h' : ⊤ ≤ p ⁻¹ᵁ x'.P.L.U c') (t : RR x' n) (m : Fin N → K) (ht : Coords x' b' m t.f) :
    ∑ j, a (m j) * valT (p ≫ φ) (x.P.L.U c) ((b j).f c) =
      valT p ((x.P.L.pull φ).U (fun _ => c) ⊓ x'.P.L.U c') (w.s (fun _ => c, c')).val ^ n *
        valT p (x'.P.L.U c') (t.f c') := by
  have e : valT p (x'.P.L.U c') (t.f c') = ∑ j, a (m j) * valT p (x'.P.L.U c') ((b' j).f c') := by
    refine (congrArg (valT p (x'.P.L.U c')) (ht c')).trans ((valT_eq p _ h' _).trans ((map_sum _ _ _).trans ?_))
    refine Finset.sum_congr rfl fun j _ => (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (valT_eq p _ h' _).symm)
    exact (valT_eq p _ h' _).symm.trans (valT_cst _ p a hp _ h' _)
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [valT_via (hb j) p c c' h h', mul_left_comm]
end GlobalTheory.KeyKa.GenericZeros
