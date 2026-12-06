-- Prove2me | Theorems.hex_48.hex_ae.Thm_P2M_GlobalTheory_ThKTorus_MajCompare_evI_mul__7bb5687ca011
-- name    : P2M_GlobalTheory_ThKTorus_MajCompare_evI_mul__7bb5687ca011
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:33:27.453636+00:00
-- url     : https://prove2.me/theorems/48ae22f8-9874-512b-a1d3-1863ab70f04b
-- title:
--   P2 M Global Theory Th KTorus Maj Compare ev I mul  7bb5687ca011: P2 M Global Theory Th KTorus Maj Compare ev I mul  7bb5687ca011
-- statement:
--   The P2 M Global Theory Th KTorus Maj Compare ev I mul  7bb5687ca011 construction uses the P2 M Global Theory Th KTorus Maj Compare ev I mul  7bb5687ca011 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockScaledNormDecay.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockScaledNormDecay.lean#L16-L17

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

theorem P2M_GlobalTheory_ThKTorus_MajCompare_evI_mul__7bb5687ca011 (F : Type) [Field F] [NumberField F] (a b : AF F) : evI F (a * b) = evI F a * evI F b := by sorry

alias «GlobalTheory».«ThKTorus».«MajCompare».«evI_mul'» := P2M_GlobalTheory_ThKTorus_MajCompare_evI_mul__7bb5687ca011
