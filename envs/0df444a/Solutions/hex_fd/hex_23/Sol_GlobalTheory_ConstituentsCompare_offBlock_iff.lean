-- Prove2me | solution 1 for GlobalTheory.ConstituentsCompare.offBlock_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:35:18.089094+00:00
-- url     : https://prove2.me/submissions/f0fe203c-2913-4b9d-9042-886a6dca2ac9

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
import Theorems.hex_e8.hex_b2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SemisimplificationConstituents_blockSum_apply
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_T_block_decomposition_fraction_field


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
theorem _root_.solution {r₀ : GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)}
    (h₀ : Continuous fun g => ((r₀ g : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (D.nd.O i)))
    (ρ : GE D.nd →* GL (Fin D.R.r) (D.nd.O i)) :
    IndefiniteRowSideFullHecke.SemisimplificationConstituents.OffBlock D i r₀ ρ ↔ IndefiniteRowSideFullHecke.ResidualConstituentShape.IsBlockComplement D.nd i r₀ ρ := by
  constructor
  · rintro ⟨-, e, he⟩
    exact ⟨e, fun g v => (he g v).trans (IndefiniteRowSideFullHecke.SemisimplificationConstituents.blockSum_apply _ _ _ _)⟩
  · rintro ⟨e, he⟩
    refine ⟨GlobalTheory.T.block_decomposition_fraction_field (D.nd.O_adic i) _ _ e h₀ (fun g v => congrArg Prod.fst (he g v)), e, fun g v => ?_⟩
    rw [IndefiniteRowSideFullHecke.SemisimplificationConstituents.blockSum_apply]
    exact he g v
end GlobalTheory.ConstituentsCompare
