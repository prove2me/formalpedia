-- Prove2me | Theorems.hex_28.hex_6a.Thm_GlobalTheory_T_galoisRep_descends_at_real_places
-- name    : GlobalTheory.T.galoisRep_descends_at_real_places
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:18:00.494485+00:00
-- url     : https://prove2.me/theorems/286aa7a6-800e-5bb1-893b-a0e3e3cbc891
-- title:
--   T: galois Rep descends at real places
-- statement:
--   The T construction uses the galois Rep descends at real places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/GaloisRepDescendsAtRealPlaces.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/GaloisRepDescendsAtRealPlaces.lean#L23-L24

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_23.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeNonzeroOfHoweUnramified
import Definitions.hex_94.hex_70.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_GeometricGaloisRepCompatibility
import Definitions.hex_37.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_NonGaloisDownLiftNonvanishing
import Definitions.hex_79.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeNonzeroOfHoweUnramifiedStatement
import Definitions.hex_b3.hex_4b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_GaloisRepDescendsAtRealPlaces
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.galoisRep_descends_at_real_places : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Hk3.HoweUnram → _root_.GlobalTheory.NRows.GeometricGaloisRepCompatibility → ∀ (D : D7) (cf : CharFrame D) (nch : NChoice D) (tp : TupTied D cf nch) (X : GlobalTheory.NJoin.RealAt D cf nch tp) j t, GlobalTheory.DownLift.TypeNZ X.R j t := by sorry
