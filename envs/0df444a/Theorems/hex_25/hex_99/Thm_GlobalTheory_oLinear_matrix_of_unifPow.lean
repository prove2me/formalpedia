-- Prove2me | Theorems.hex_25.hex_99.Thm_GlobalTheory_oLinear_matrix_of_unifPow
-- name    : GlobalTheory.oLinear_matrix_of_unifPow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:45:40.699278+00:00
-- url     : https://prove2.me/theorems/25991124-7acd-5792-beb0-1f0b59b5c27d
-- title:
--   Global Theory: o Linear matrix of unif Pow
-- statement:
--   The Global Theory construction uses the o Linear matrix of unif Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/OLinearMatrixOfUnifPow.lean#L122-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/OLinearMatrixOfUnifPow.lean#L122-L147

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_b5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusProj
import Definitions.hex_55.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OLinearMatrixOfUnifPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
attribute [local instance] PowMatrixLinear.splitTorus_isCommMonObj
open PowMatrixLinear

theorem GlobalTheory.oLinear_matrix_of_unifPow : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (j : ℕ) (D D' : DegData R I) (A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G G' : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre D.toPre j) (pA : IsPowPolAV A' A j) (pG : IsPowGrp G' G j) (U' : Unif I D' A' G') (U : Unif I D A G) (_ : UnifPowOf2 pD pA pG U' U) (O : Type) [Ring O] [StarRing O] [Module O D.toPre.X] [Module (Matrix (Fin j) (Fin j) O) D'.toPre.X] (ιD : D.OAct O) (ιA : A.OAct O) (ιG : RingAct G O) (ιD' : D'.OAct (Matrix (Fin j) (Fin j) O)) (ιA' : A'.OAct (Matrix (Fin j) (Fin j) O)) (ιG' : RingAct G' (Matrix (Fin j) (Fin j) O)), U.OLinear O ιD ιA ιG → (∀ (m : (Matrix (Fin j) (Fin j) O)) (x : D'.toPre.X) (i : Fin j), pD.xe (m • x) i = ∑ l, m i l • pD.xe x l) → (∀ (m : (Matrix (Fin j) (Fin j) O)) (i : Fin j), ιD'.onB.act m ≫ pD.pw.pr i = ∏ l, pD.pw.pr l ≫ ιD.onB.act (m i l)) → (∀ (m : (Matrix (Fin j) (Fin j) O)) (i : Fin j), ιA'.act m ≫ pA.pr i = ∏ l, pA.pr l ≫ ιA.act (m i l)) → (∀ (m : (Matrix (Fin j) (Fin j) O)) (i : Fin j), ιG'.act m ≫ pG.pr i = ∏ l, pG.pr l ≫ ιG.act (m i l)) → U'.OLinear (Matrix (Fin j) (Fin j) O) ιD' ιA' ιG' := by sorry
