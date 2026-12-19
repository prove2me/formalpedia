-- Prove2me | Theorems.hex_26.hex_2c.Thm_UpperTheory_V_Z_Gam_regroupBC
-- name    : UpperTheory.V.Z.Gam.regroupBC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:39:26.852541+00:00
-- url     : https://prove2.me/theorems/262c3f52-23d4-5a42-bbfd-d84bbd1890a1
-- title:
--   Gam: regroup BC
-- statement:
--   The Gam construction uses the regroup BC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/GammaLaurentFactors/LocalEmbeddingNorms/RegroupBC.lean#L134-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/GammaLaurentFactors/LocalEmbeddingNorms/RegroupBC.lean#L134-L157

import Definitions.hex_d9.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_MatchIndOf
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound
import Definitions.hex_16.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_RegroupBC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
open GroundTheory.Global.SemiLocal
open UpperTheory.V.Z.Gam.BaseChangeLocalFactorRegrouping

theorem UpperTheory.V.Z.Gam.regroupBC :
    UpperTheory.V.Z.Gam.RegroupBC := by sorry
