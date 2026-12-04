-- Prove2me | solution 1 for GlobalTheory.Mem.PreXModel.piG_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:06.55029+00:00
-- url     : https://prove2.me/submissions/5c53457c-ea0e-454e-abe8-7edcaf2d4b6b

import Mathlib
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_83.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHcParamCodeWord
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelevelCoprimeOfModOne
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModulusBbDisjoint
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormNonnegOfImagQuadratic
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
import Definitions.hex_ff.hex_cd.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_MuParallel
import Definitions.hex_4b.hex_03.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPreDataDyadicFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PreXModel
open Formalism.BasicNotions NumberField IsDedekindDomain
namespace GlobalTheory.Mem.PreXModel
theorem _root_.solution (B : Pre) (X : PreX B) (i : Fin 2) : (X.piG i : B.host.E) ≠ 1 := by
  intro h
  have hn := X.piG_norm i
  rw [h, map_one, one_mul] at hn
  have : B.host.g i = 1 := by exact_mod_cast hn.symm
  exact (B.host.g_prime i).one_lt.ne' this
end GlobalTheory.Mem.PreXModel
