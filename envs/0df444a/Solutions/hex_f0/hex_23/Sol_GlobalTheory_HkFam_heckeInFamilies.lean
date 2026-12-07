-- Prove2me | solution 1 for GlobalTheory.HkFam.heckeInFamilies
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:57:21.646211+00:00
-- url     : https://prove2.me/submissions/253389b2-b4b7-4835-8bf1-0ece644cb743

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_c9.hex_45.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_HeckeInFamilies
import Definitions.hex_a6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyHeckeCorrespondenceSchemeStatement
import Definitions.hex_91.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHeckeQuotientReducedBaseStatement
import Definitions.hex_47.hex_64.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeCorrespondenceSecondProjectionFiniteEtaleStatement
import Definitions.hex_f1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeKernelSchemeGeometricPointsEqKernelsStatement
import Definitions.hex_2d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTransferPts
import Definitions.hex_96.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeInFamilies
import Theorems.hex_0f.hex_59.Thm_GlobalTheory_HkFam_pointQuot_snd
import Theorems.hex_1a.hex_a7.Thm_GlobalTheory_T_existsUnique_heckeQuotient_reducedBase
import Theorems.hex_5a.hex_22.Thm_GlobalTheory_T_heckeCorrespondence_secondProjection_finite_etale
import Theorems.hex_3e.hex_ac.Thm_GlobalTheory_T_heckeKernelScheme_geometric_points_eq_kernels
import Theorems.hex_b2.hex_48.Thm_GlobalTheory_T_nonempty_heckeCorrespondenceScheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
open GlobalTheory GlobalTheory.HkFam
theorem solution : HeckeInFamilies := by
  intro E _ _ _ H D l Xo 𝔓 p i hr hA
  refine ⟨?_, fun S s o C j h₁ h₂ h₃ h₄ h₅ => GlobalTheory.T.existsUnique_heckeQuotient_reducedBase E H D l Xo 𝔓 p i S s o C j hr hA h₁ h₂ h₃ h₄ h₅⟩
  obtain ⟨Z⟩ := GlobalTheory.T.nonempty_heckeCorrespondenceScheme E H D l Xo 𝔓 p i hr hA
  obtain ⟨a, b, c⟩ := GlobalTheory.T.heckeCorrespondence_secondProjection_finite_etale E H D l Xo 𝔓 p i Z hr hA
  obtain ⟨d, e⟩ := GlobalTheory.T.heckeKernelScheme_geometric_points_eq_kernels E H D l Xo 𝔓 p i Z.toKerScheme hA
  exact ⟨Z, a, b, fun h => ⟨e h, c h⟩, fun k _ _ y C hC =>
    ⟨d k y C hC, fun z hz => pointQuot_snd E H D l Xo 𝔓 p i Z hA k z y C hz⟩⟩
