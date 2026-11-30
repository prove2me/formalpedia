-- Prove2me | Theorems.hex_15.hex_f6.Thm_Parikh_InsertionSequence_append
-- name    : Parikh.InsertionSequence.append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T09:49:19.951893+00:00
-- url     : https://prove2.me/theorems/15f667e6-1a3f-4eb8-a041-a65866366549
-- title:
--   Insertion Sequence: append
-- statement:
--   Concatenate insertion sequences, retaining the ordered list of contexts.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/Parikh/Decomposition.lean#L216-L223
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/Parikh/Decomposition.lean#L216-L223

module
public import Definitions.hex_a9.hex_51.Def_LeanPool_Parikh_GrammarTrees
public import Definitions.hex_53.hex_b8.Def_LeanPool_Parikh_BoundedCutSupport
public import Definitions.hex_6d.hex_51.Def_LeanPool_Parikh_ParseTreePaths
public import Definitions.hex_82.hex_91.Def_LeanPool_Parikh_TreePlugging
public import Definitions.hex_89.hex_3f.Def_LeanPool_Parikh_TreeReplacement
public import Mathlib.Algebra.Order.Group.Nat
public import Definitions.hex_80.hex_b3.Def_LeanPool_Parikh_Decomposition
set_option autoImplicit true
@[expose] public section
public section
open Parikh
variable {T : Type*}

theorem Parikh.InsertionSequence.append {g : ContextFreeGrammar T}
    {B middle t : ParseTree T g.NT} {Cs Ds : List (ParseTree T g.NT)}
    (first : InsertionSequence g B Cs middle)
    (second : InsertionSequence g middle Ds t) :
    InsertionSequence g B (Cs ++ Ds) t := by sorry
