-- Prove2me | Theorems.hex_0f.hex_6e.Thm_GlobalTheory_StairDepth_moved_supp
-- name    : GlobalTheory.StairDepth.moved_supp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:32:43.839477+00:00
-- url     : https://prove2.me/theorems/0f6ea7fc-d631-56de-9b86-8be9204e737c
-- title:
--   Stair Depth: moved supp
-- statement:
--   The Stair Depth construction uses the moved supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StairDepth.lean#L81-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StairDepth.lean#L81-L91

import Mathlib
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_16.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorDependsBelowAndSmallTranslationInvaria
import Definitions.hex_60.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorVanishesUnlessLastRowBounded
import Definitions.hex_11.hex_8d.Def_Development_AutomorphicArithmetic_LocalEmbeddings_StairDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
open GlobalTheory GlobalTheory.StairDepth
variable {k : Type} [Field k] {G : Grid k}
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.StairDepth.moved_supp {ϖ : kˣ} {e : ℕ}
    {T : G.Args → ℂ} (hT : G.IsTensor ϖ e (oppositePath G.m) T) (keep : Bool) {z : G.Args}
    (hz : moved G keep (dg G ϖ e) T z ≠ 0) {b : Edge} (hb : b ∈ oppositePath G.m) (r : Fin (G.rank b.tgt))
    (s : Fin (G.rank b.src)) :
    valuation k ((wt G ϖ e b.tgt r : k) * z b r s * ((wt G ϖ e b.src s)⁻¹ : kˣ)) ≤ 1 := by sorry
