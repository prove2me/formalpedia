-- Prove2me | Theorems.hex_0c.hex_75.Thm_Subgroup_PrimeNormalChain_map
-- name    : Subgroup.PrimeNormalChain.map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:12:25.323397+00:00
-- url     : https://prove2.me/theorems/0c75016e-237d-40bd-8ccd-f6814025adcc
-- title:
--   Prime Normal Chain: map
-- statement:
--   Transport a prime-normal chain through an injective homomorphism.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimeNormalChain.lean#L31-L47
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimeNormalChain.lean#L31-L47

module
public import Mathlib.GroupTheory.IndexNormal
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
set_option autoImplicit true
@[expose] public section
public section
open Subgroup
universe u v
open Subgroup.PrimeNormalChain

theorem Subgroup.PrimeNormalChain.map {G : Type u} {G' : Type v} [Group G] [Group G']
    {H : Subgroup G} (c : PrimeNormalChain H) (f : G →* G')
    (hf : Function.Injective f) : PrimeNormalChain (H.map f) := by sorry
