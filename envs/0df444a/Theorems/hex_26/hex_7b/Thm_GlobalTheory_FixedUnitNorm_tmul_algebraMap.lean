-- Prove2me | Theorems.hex_26.hex_7b.Thm_GlobalTheory_FixedUnitNorm_tmul_algebraMap
-- name    : GlobalTheory.FixedUnitNorm.tmul_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:24:54.012919+00:00
-- url     : https://prove2.me/theorems/267bc0d7-9ddc-53e9-a802-1da31fa09d03
-- title:
--   Fixed Unit Norm: tmul algebra Map
-- statement:
--   The Fixed Unit Norm construction uses the tmul algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsNormOfConjFixedUnitTamePlace.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsNormOfConjFixedUnitTamePlace.lean#L31-L33

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceIdempotentActsOnSupportedAndOff
import Definitions.hex_20.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqIdOfIsUnramifiedAt
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_e3.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SigV
import Definitions.hex_3d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalIntegersTensorCoordsPrimeToDiscriminantStatement
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionTensorRelativeBasisCoordsUniqueStatement
import Definitions.hex_33.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsEqAdicCompletionIntegersStatement
import Definitions.hex_0c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralAdeleAtPlaceWithComponentStatement
import Definitions.hex_19.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdeleComponentAtFinitePlaceIntegralMemLocalTensoStatement
import Definitions.hex_58.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegerOfRelativeTraceNormIntegralStatement
import Definitions.hex_c5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormOfConjFixedUnitTamePlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace
open IsDedekindDomain NumberField GlobalTheory.FixedUnitNorm
open scoped TensorProduct
open GlobalTheory GlobalTheory.FixedUnitNorm
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.FixedUnitNorm.tmul_algebraMap (D : D7) (v : Pl D) (c : Fv D.host.F v) (f : D.host.F) :
    c ⊗ₜ[D.host.F] (algebraMap D.host.F D.host.E f) = (algebraMap D.host.F (Fv D.host.F v) f * c) ⊗ₜ[D.host.F] (1 : D.host.E) := by sorry
