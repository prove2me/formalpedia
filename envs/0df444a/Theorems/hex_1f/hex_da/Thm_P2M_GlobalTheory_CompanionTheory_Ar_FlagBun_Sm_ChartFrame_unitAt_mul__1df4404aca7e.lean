-- Prove2me | Theorems.hex_1f.hex_da.Thm_P2M_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_ChartFrame_unitAt_mul__1df4404aca7e
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_ChartFrame_unitAt_mul__1df4404aca7e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:36:48.288098+00:00
-- url     : https://prove2.me/theorems/1fda0f9a-4c7d-5d1f-a96c-5a3554eb50b3
-- title:
--   P2 M Global Theory Companion Theory Ar Flag Bun Sm Chart Frame unit At mul  1df4404aca7e: P2 M Global Theory Companion Theory Ar Flag Bun Sm Chart Frame unit At mul  1df4404aca7e
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flag Bun Sm Chart Frame unit At mul  1df4404aca7e construction uses the P2 M Global Theory Companion Theory Ar Flag Bun Sm Chart Frame unit At mul  1df4404aca7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistedFrameInChart.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistedFrameInChart.lean#L28-L35

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_f8.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedFrameInChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
open GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.ChartFrame
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem P2M_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_ChartFrame_unitAt_mul__1df4404aca7e {p : Cpt ξ} {f g : Ω} (hf : unitAt ξ p f) (hg : unitAt ξ p g) :
    unitAt ξ p (f * g) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«FlagBun».«Sm».«ChartFrame».«unitAt_mul'» := P2M_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_ChartFrame_unitAt_mul__1df4404aca7e
