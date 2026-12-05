-- Prove2me | Theorems.hex_0f.hex_19.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_map_orderEmb_6e2754c81d1c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_map_orderEmb_6e2754c81d1c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:51:20.326909+00:00
-- url     : https://prove2.me/theorems/0f195781-eef9-5b2d-9558-e1c6f36141e9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TD map order Emb 6e2754c81d1c: P2 M Global Theory Companion Theory Hypotheses  TD map order Emb 6e2754c81d1c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TD map order Emb 6e2754c81d1c construction uses the P2 M Global Theory Companion Theory Hypotheses  TD map order Emb 6e2754c81d1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfJhMultEqOne.lean#L236-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfJhMultEqOne.lean#L236-L243

import Mathlib
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicProductEquivProductOfPartitionStatement
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_86.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfJhMultEqOne
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TD
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.LocGL.SupportUnique GlobalTheory.SplitRead GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_map_orderEmb_6e2754c81d1c {s : ℕ} {β : Type*} (T : Finset (Fin s)) (g : Fin s → β) :
    Finset.univ.val.map (fun a : Fin T.card => g (T.orderEmbOfFin rfl a)) = T.val.map g := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TD».«map_orderEmb» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_map_orderEmb_6e2754c81d1c
