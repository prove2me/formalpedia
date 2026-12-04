-- Prove2me | Theorems.hex_35.hex_00.Thm_GlobalTheory_StairDepth_colVar_le
-- name    : GlobalTheory.StairDepth.colVar_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:38:39.016796+00:00
-- url     : https://prove2.me/theorems/350066b0-0248-53cd-a97b-9ef05eb4bf94
-- title:
--   Stair Depth: col Var le
-- statement:
--   The Stair Depth construction uses the col Var le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StairDepth.lean#L175-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StairDepth.lean#L175-L202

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
variable (hs : 1 ≤ G.s)

theorem GlobalTheory.StairDepth.colVar_le {ϖ : kˣ} {e : ℕ} {T : G.Args → ℂ} (hT : G.IsTensor ϖ e (oppositePath G.m) T) (keep : Bool)
    {x : ColArgs G} {y : RowArgs G} {u : Vars G} (hz : moved G keep (dg G ϖ e) T (fill hs x y u) ≠ 0)
    (j : Fin (G.m - 1)) (hj : (j : ℕ) + 2 = G.m) (r : Fin (topRank G (j + 1))) :
    valuation k (((ϖ ^ e : kˣ) : k) * colVar x u j r) ≤ 1 := by sorry
