-- Prove2me | Theorems.hex_3a.hex_fb.Thm_GlobalTheory_GraphCut_vol_inv
-- name    : GlobalTheory.GraphCut.vol_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:07:18.491706+00:00
-- url     : https://prove2.me/theorems/3afb88cd-970d-56f9-a554-28e107f86277
-- title:
--   Graph Cut: vol inv
-- statement:
--   The Graph Cut construction uses the vol inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/GraphInversionEndomorphismCutBoundedDegree.lean#L40-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/GraphInversionEndomorphismCutBoundedDegree.lean#L40-L61

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_68.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsBasisOfIsField
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalPolarisationVolumeFormSymmetricAmpleStatement
import Definitions.hex_a5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaSectionsVeryAmplePeriodicStatement
import Definitions.hex_24.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemSubringOfLocalInverse
import Definitions.hex_57.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianVarietyCutOutBoundedDegreeTorsionStatement
import Definitions.hex_90.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HilbertFunctionEndomorphismGraphOfTorsionActionStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GraphInversionEndomorphismCutBoundedDegree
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
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM GlobalTheory.ZV GlobalTheory.CechPic
noncomputable section
open GlobalTheory GlobalTheory.GraphCut

theorem GlobalTheory.GraphCut.vol_inv (H1 : Out.Laws) (H2 : Out.Laws2) (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (N : ℕ)
    (hN : 1 ≤ N) :
    SymB (graphLB P.L ((𝟙 P.A)⁻¹ : P.A ⟶ P.A).left N) ∧
      ∀ e ≥ 1, SectionsHaveFiniteDimension P.A.hom (lbPow (graphLB P.L ((𝟙 P.A)⁻¹ : P.A ⟶ P.A).left N) e) ((N * 2) ^ P.g * e ^ P.g) := by sorry
