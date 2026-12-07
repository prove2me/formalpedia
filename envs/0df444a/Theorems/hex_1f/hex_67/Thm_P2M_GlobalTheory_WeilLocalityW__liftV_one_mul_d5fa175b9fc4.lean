-- Prove2me | Theorems.hex_1f.hex_67.Thm_P2M_GlobalTheory_WeilLocalityW__liftV_one_mul_d5fa175b9fc4
-- name    : P2M_GlobalTheory_WeilLocalityW__liftV_one_mul_d5fa175b9fc4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:45:13.610781+00:00
-- url     : https://prove2.me/theorems/1f676d30-e0bc-5e21-b4be-6e3601a18f18
-- title:
--   P2 M Global Theory Weil Locality W  lift V one mul d5fa175b9fc4: P2 M Global Theory Weil Locality W  lift V one mul d5fa175b9fc4
-- statement:
--   The P2 M Global Theory Weil Locality W  lift V one mul d5fa175b9fc4 construction uses the P2 M Global Theory Weil Locality W  lift V one mul d5fa175b9fc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationLocalAtFinitePlaceUnitaryGroup.lean#L42-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationLocalAtFinitePlaceUnitaryGroup.lean#L42-L54

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_56.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ComplementaryThetaInert_f980e4d7288fd492
import Definitions.hex_95.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryCommutingHeisenbergActsFibrewiseStatement
import Definitions.hex_40.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMemOfMemStatement
import Definitions.hex_1a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzRestrictFinitePlaceMemSchwartzBruhStatement
import Definitions.hex_3a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunctionStatement
import Definitions.hex_ba.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicAddCharNontrivialFinitePlaceStatement
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalAtFinitePlaceUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.WeilLocalityW'

theorem P2M_GlobalTheory_WeilLocalityW__liftV_one_mul_d5fa175b9fc4 {F : Type} [Field F] [NumberField F] (v : Pl F) (b : AF F) :
    GlobalTheory.LatVac.liftV v 1 * b = GlobalTheory.LatVac.liftV v (evFin F v b) := by sorry

alias «GlobalTheory».«WeilLocalityW'».«liftV_one_mul» := P2M_GlobalTheory_WeilLocalityW__liftV_one_mul_d5fa175b9fc4
