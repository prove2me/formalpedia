-- Prove2me | Theorems.hex_19.hex_4a.Thm_DeciSigma1_Semantics_isRegular_univ
-- name    : DeciSigma1.Semantics.isRegular_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:40:16.027721+00:00
-- url     : https://prove2.me/theorems/194aec50-4ce0-4932-afba-e3f303c485c1
-- title:
--   Semantics: is Regular univ
-- statement:
--   The language of all paths is regular.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Semantics/Classes.lean#L83-L86
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Semantics/Classes.lean#L83-L86

module
public import Definitions.hex_2e.hex_93.Def_LeanPool_DeciSigma1_Automata_Basic
public import Definitions.hex_f3.hex_7a.Def_LeanPool_DeciSigma1_Semantics_Tree
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Finite.Prod
public import Definitions.hex_45.hex_df.Def_LeanPool_DeciSigma1_Semantics_Classes
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Semantics
open DeciSigma1.Automata
variable {n : ℕ}

theorem DeciSigma1.Semantics.isRegular_univ : IsRegular (Set.univ : Language n) := by sorry
