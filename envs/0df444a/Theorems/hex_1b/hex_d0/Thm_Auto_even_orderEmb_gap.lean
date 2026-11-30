-- Prove2me | Theorems.hex_1b.hex_d0.Thm_Auto_even_orderEmb_gap
-- name    : Auto.even_orderEmb_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:04.188764+00:00
-- url     : https://prove2.me/theorems/1bd0837a-2f2f-4186-b20b-2d3f7af60084
-- title:
--   Auto: even order Emb gap
-- statement:
--   The Auto construction uses the even order Emb gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L679-L696
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L679-L696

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

theorem Auto.even_orderEmb_gap {J : ℕ} (s : Finset (Fin J)) :
    ∀ i j : Fin ((s.filter fun x ↦ x.val % 2 = 0).card), i < j →
      ((s.filter fun x ↦ x.val % 2 = 0).orderEmbOfFin rfl i).val + 1 <
        ((s.filter fun x ↦ x.val % 2 = 0).orderEmbOfFin rfl j).val := by sorry
