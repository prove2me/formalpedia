-- Prove2me | Theorems.hex_15.hex_7a.Thm_P2M_GlobalTheory_T_heckeStdTw_cover__5e41d0908a95
-- name    : P2M_GlobalTheory_T_heckeStdTw_cover__5e41d0908a95
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:18:18.832381+00:00
-- url     : https://prove2.me/theorems/157a0856-1a26-5bbd-9614-bf21d24804e6
-- title:
--   P2 M Global Theory T hecke Std Tw cover  5e41d0908a95: P2 M Global Theory T hecke Std Tw cover  5e41d0908a95
-- statement:
--   The P2 M Global Theory T hecke Std Tw cover  5e41d0908a95 construction uses the P2 M Global Theory T hecke Std Tw cover  5e41d0908a95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/HeckeStdTwCoverStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/HeckeStdTwCoverStatement.lean#L14-L15

import Definitions.hex_35.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeStandardTwistStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CharacterChoiceData
import Definitions.hex_fe.hex_7e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeOpen
import Definitions.hex_17.hex_28.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeStdTwCover
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_d6.hex_cb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeStdTwCoverStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_heckeStdTw_cover__5e41d0908a95 : ∀ (hL : _root_.UpperTheory.Zero.LLC.RecTExists) (D : D7) (P : _root_.GlobalTheory.NPin.CharacterChoiceData hL D), HeckeStdTw P.H.cover.B := by sorry

alias «GlobalTheory».«T».«heckeStdTw_cover'» := P2M_GlobalTheory_T_heckeStdTw_cover__5e41d0908a95
