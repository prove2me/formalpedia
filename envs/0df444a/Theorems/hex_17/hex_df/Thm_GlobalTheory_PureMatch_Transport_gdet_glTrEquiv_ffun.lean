-- Prove2me | Theorems.hex_17.hex_df.Thm_GlobalTheory_PureMatch_Transport_gdet_glTrEquiv_ffun
-- name    : GlobalTheory.PureMatch.Transport.gdet_glTrEquiv_ffun
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:46:21.008594+00:00
-- url     : https://prove2.me/theorems/17dfdda0-dc18-5f2d-b6b2-739fa1d6163c
-- title:
--   Transport: gdet gl Tr Equiv ffun
-- statement:
--   The Transport construction uses the gdet gl Tr Equiv ffun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaFunctionTransportLocalFieldIso.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaFunctionTransportLocalFieldIso.lean#L14-L19

import Mathlib
import Definitions.hex_9f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousComplEquivSymm
import Definitions.hex_9b.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaFunctionTransportLocalFieldIso
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
open GlobalTheory.SplitFlip GlobalTheory.FlipMatch GlobalTheory.FlipMatch.FieldTransport GlobalTheory.PureMatch.Transport
noncomputable section
open GlobalTheory GlobalTheory.PureMatch GlobalTheory.PureMatch.Transport
variable {k k' : Type} [Field k] [Field k'] {A A' D A₂ A₂' D₂ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype D] [DecidableEq D] [Fintype A₂] [DecidableEq A₂] [Fintype A₂'] [DecidableEq A₂'] [Fintype D₂] [DecidableEq D₂]

theorem GlobalTheory.PureMatch.Transport.gdet_glTrEquiv_ffun (j : k ≃+* k') (e : D₂ ≃ D) (g : GL D k) :
    gdet (glTrEquiv j e g) = Units.map (j : k →* k') (gdet g) := by sorry
