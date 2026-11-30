-- Prove2me | Theorems.hex_43.hex_71.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_add_left__df567e8fc027
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_add_left__df567e8fc027
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:47:37.850153+00:00
-- url     : https://prove2.me/theorems/4371823e-64f7-5730-9e87-b8a5d535e89b
-- title:
--   P2 M Global Theory Companion Theory Ar Cusp Period Iso ip add left  df567e8fc027: P2 M Global Theory Companion Theory Ar Cusp Period Iso ip add left  df567e8fc027
-- statement:
--   The P2 M Global Theory Companion Theory Ar Cusp Period Iso ip add left  df567e8fc027 construction uses the P2 M Global Theory Companion Theory Ar Cusp Period Iso ip add left  df567e8fc027 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsometryPreservesHermitianAndAction.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsometryPreservesHermitianAndAction.lean#L12-L13

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_fa.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PeriodIso
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_add_left__df567e8fc027 (R : RiemLat E g Λ) (x x' y : Fin g → ℂ) : R.ip (x + x') y = R.ip x y + R.ip x' y := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Cusp».«PeriodIso».«ip_add_left'» := P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_add_left__df567e8fc027
