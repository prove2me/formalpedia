-- Prove2me | Theorems.hex_28.hex_c0.Thm_GlobalTheory_Mem_Top_GrpTrue_typeIdempotent_coeff_across_layers
-- name    : GlobalTheory.Mem.Top.GrpTrue.typeIdempotent_coeff_across_layers
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:28:12.196595+00:00
-- url     : https://prove2.me/theorems/28c046f5-d5ef-599e-a195-09519a88c381
-- title:
--   Grp True: type Idempotent coeff across layers
-- statement:
--   The Grp True construction uses the type Idempotent coeff across layers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeIdempotentCoeffAcrossLayers.lean#L186-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeIdempotentCoeffAcrossLayers.lean#L186-L188

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaOfOfIsCharLab
import Definitions.hex_80.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsRest
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedDataCharacter
import Definitions.hex_93.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentThetaData
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZOfCoeffMem
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.L2.Host GlobalTheory.Mem GlobalTheory.MemN GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.Mem.TypePl NumberField IsDedekindDomain Polynomial
attribute [local instance] factType
open GlobalTheory.Mem.Top.GrpTrue
variable {B : Base} {C C' : Cols B} {W : RowsRest B C} {W' : RowsRest B C'} {N : NStage B C W} {N' : NStage B C' W'}
  {f : Fr B.toPre}

theorem GlobalTheory.Mem.Top.GrpTrue.typeIdempotent_coeff_across_layers (h : GrpTrue N f) (h' : GrpTrue N' f) (g : G0g N.nd) :
    N'.ntypes.e0.coeff (grpEquiv N.naut N'.naut g) = N.ntypes.e0.coeff g := by sorry
