-- Prove2me | Theorems.hex_1e.hex_78.Thm_P2M_GlobalTheory_ThKTorus_MajCompare_evI_add__019442bd0873
-- name    : P2M_GlobalTheory_ThKTorus_MajCompare_evI_add__019442bd0873
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:33:45.065525+00:00
-- url     : https://prove2.me/theorems/1e78a53d-9edb-5e17-9c09-94af3147aa44
-- title:
--   P2 M Global Theory Th KTorus Maj Compare ev I add  019442bd0873: P2 M Global Theory Th KTorus Maj Compare ev I add  019442bd0873
-- statement:
--   The P2 M Global Theory Th KTorus Maj Compare ev I add  019442bd0873 construction uses the P2 M Global Theory Th KTorus Maj Compare ev I add  019442bd0873 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockScaledNormDecay.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockScaledNormDecay.lean#L13-L14

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_ae.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockScaledNormDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorus GlobalTheory.ThKTorus.MajCompare

theorem P2M_GlobalTheory_ThKTorus_MajCompare_evI_add__019442bd0873 (F : Type) [Field F] [NumberField F] (a b : AF F) : evI F (a + b) = evI F a + evI F b := by sorry

alias «GlobalTheory».«ThKTorus».«MajCompare».«evI_add'» := P2M_GlobalTheory_ThKTorus_MajCompare_evI_add__019442bd0873
