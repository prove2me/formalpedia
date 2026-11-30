-- Prove2me | Theorems.hex_42.hex_66.Thm_Auto_odd_orderEmb_gap
-- name    : Auto.odd_orderEmb_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:25.078135+00:00
-- url     : https://prove2.me/theorems/42666828-f3d7-59e2-a33e-85411f7ac945
-- title:
--   Auto: odd order Emb gap
-- statement:
--   The Auto construction uses the odd order Emb gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L698-L715
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L698-L715

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.odd_orderEmb_gap {J : ℕ} (s : Finset (Fin J)) :
    ∀ i j : Fin ((s.filter fun x ↦ x.val % 2 ≠ 0).card), i < j →
      ((s.filter fun x ↦ x.val % 2 ≠ 0).orderEmbOfFin rfl i).val + 1 <
        ((s.filter fun x ↦ x.val % 2 ≠ 0).orderEmbOfFin rfl j).val := by sorry
