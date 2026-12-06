-- Prove2me | Theorems.hex_2c.hex_89.Thm_GlobalTheory_ArchUniq_evI_eq_evIHom
-- name    : GlobalTheory.ArchUniq.evI_eq_evIHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:34:13.867538+00:00
-- url     : https://prove2.me/theorems/2c89999e-29b4-5312-8321-c4f02e5a51c4
-- title:
--   Arch Uniq: ev I eq ev IHom
-- statement:
--   The Arch Uniq construction uses the ev I eq ev IHom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActsRhoOfAtInf.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActsRhoOfAtInf.lean#L14-L14

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_f3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsRhoOfAtInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap Matrix TensorProduct Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchUniq
open GlobalTheory GlobalTheory.ArchUniq

theorem GlobalTheory.ArchUniq.evI_eq_evIHom {F : Type} [Field F] [NumberField F] (a : AF F) : evI F a = evIHom F a := by sorry
