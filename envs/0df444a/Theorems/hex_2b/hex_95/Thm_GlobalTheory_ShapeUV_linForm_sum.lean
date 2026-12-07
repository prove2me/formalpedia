-- Prove2me | Theorems.hex_2b.hex_95.Thm_GlobalTheory_ShapeUV_linForm_sum
-- name    : GlobalTheory.ShapeUV.linForm_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:29:26.419045+00:00
-- url     : https://prove2.me/theorems/2b952c14-7101-5e8e-b063-abd20cf09861
-- title:
--   Shape UV: lin Form sum
-- statement:
--   The Shape UV construction uses the lin Form sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearWeilFunctionalGoodPlaceEquivariant.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearWeilFunctionalGoodPlaceEquivariant.lean#L69-L76

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_7f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSmulOfCommuteHeisenbergLinearModelSchwartzBruhStatement
import Definitions.hex_ad.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceAdelicMatrixGivenComponentsStatement
import Definitions.hex_53.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianSplitSymplecticPairStatement
import Definitions.hex_46.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTraceSupportedAtSplitPlaceStatement
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_1d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEqStatement
import Definitions.hex_48.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryAdelicSchwartzOfNonzeroLocalStatement
import Definitions.hex_d0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartzStatement
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_b6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalGoodPlaceEquivariant
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ShapeUV

theorem GlobalTheory.ShapeUV.linForm_sum {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (l : Matrix m n K →ₗ[K] K) (Y : Matrix m n K) :
    l Y = ∑ k, ∑ j, Y k j * l (Matrix.single k j 1) := by sorry
