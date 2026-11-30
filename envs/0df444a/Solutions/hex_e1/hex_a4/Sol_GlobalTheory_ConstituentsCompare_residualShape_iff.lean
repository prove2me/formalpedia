-- Prove2me | solution 1 for GlobalTheory.ConstituentsCompare.residualShape_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:04:00.674131+00:00
-- url     : https://prove2.me/submissions/fed97f3b-e88d-4e87-9168-05d8fd0804af

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_36.hex_93.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstituentShape
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ee.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplificationStatement
import Definitions.hex_d7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOfStatement
import Definitions.hex_27.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimplificationUniqueUpToConjStatement
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimplificationOfLinearEquivStatement
import Definitions.hex_75.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfSimpleSSupStatement
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockSumSemisimpleStatement
import Definitions.hex_be.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IrreducibleSpanAfterMapStatement
import Definitions.hex_92.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRestrictEqTopOfSimpleStatement
import Definitions.hex_89.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrredOfAbsIrrStatement
import Definitions.hex_c4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AbsIrrDistinctMapSurjectiveStatement
import Definitions.hex_a1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionFractionFieldStatement
import Definitions.hex_17.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingIntegralContinuousStatement
import Definitions.hex_92.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageFiniteExtensionStatement
import Definitions.hex_0c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlacesStatement
import Definitions.hex_b3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSSRepMapOfAbsIrrDistinct
import Theorems.hex_ae.hex_73.Thm_GlobalTheory_ConstituentsCompare_isSemisimplificationOf_iff
import Theorems.hex_0d.hex_9f.Thm_GlobalTheory_ConstituentsCompare_charpoly_redK
import Theorems.hex_73.hex_b7.Thm_GlobalTheory_ConstituentsCompare_charpoly_residualBlockSum
import Theorems.hex_4c.hex_4d.Thm_GlobalTheory_T_block_sum_semisimple
import Theorems.hex_54.hex_d6.Thm_GlobalTheory_T_charpoly_eq_of_semisimplification
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_T_isIrred_of_absIrr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstituentsCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open Polynomial Formalism.ConjugateSelfDual
variable (D : D7) (i : D.nd.Loc)
variable {D i}
namespace GlobalTheory.ConstituentsCompare
theorem _root_.solution (hBN : BrauerNesbitt) (r : IndefiniteRowSideFullHecke.SemisimplificationConstituents.RepFam D i)
    (ρ : GE D.nd →* GL (Fin D.R.r) (D.nd.O i)) :
    IndefiniteRowSideFullHecke.ResidualConstituentShape.ResidualShape D.nd i r ρ ↔
      IndefiniteRowSideFullHecke.SemisimplificationConstituents.ResidualShape D i r ρ ∧ AbsIrrSub (redRep D.nd i ρ) ⊤ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hirr : IndefiniteRowSideFullHecke.SemisimplificationConstituents.IsIrred (IndefiniteRowSideFullHecke.SemisimplificationConstituents.redK D i ρ) := GlobalTheory.T.isIrred_of_absIrr (redRep D.nd i ρ) h2
    refine ⟨⟨fun x => (isSemisimplificationOf_iff hBN _ _).2 ⟨GlobalTheory.T.block_sum_semisimple _ _ hirr, fun g => ?_⟩, hirr, h1⟩, h2⟩
    rw [charpoly_residualBlockSum, charpoly_redK, h3 x g]
  · rintro ⟨⟨h1, -, h3⟩, h4⟩
    refine ⟨h3, h4, fun x g => ?_⟩
    rw [← charpoly_residualBlockSum, ← charpoly_redK, GlobalTheory.T.charpoly_eq_of_semisimplification _ _ (h1 x) g]
end GlobalTheory.ConstituentsCompare
