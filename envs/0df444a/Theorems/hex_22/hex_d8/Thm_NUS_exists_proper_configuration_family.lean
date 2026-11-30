-- Prove2me | Theorems.hex_22.hex_d8.Thm_NUS_exists_proper_configuration_family
-- name    : NUS.exists_proper_configuration_family
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:25:11.032481+00:00
-- url     : https://prove2.me/theorems/22d84fbf-5f3f-4dfe-91c1-066e8af51df8
-- title:
--   NUS: exists proper configuration family
-- statement:
--   A selected collection of proper labels with distinct types gives exactly the
--   configuration family required by the common-cut lemma.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1609-L1656
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1609-L1656

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.exists_proper_configuration_family {V : Type*} [Fintype V] [DecidableEq V]
    (J : Finset V) (ν : V → Multiset V)
    (hproper : ∀ j ∈ J, j ∉ ν j ∧ (ν j).card = 2)
    (hinj : Set.InjOn ν (J : Set V)) :
    ∃ F : Finset (Configuration V),
      F.card = J.card ∧
      Set.InjOn Configuration.j (F : Set (Configuration V)) ∧
      Set.InjOn Configuration.τ (F : Set (Configuration V)) ∧
      (∀ (T : Finset V) (c : Configuration V), c ∈ F → Hits T c →
        ∃ j ∈ J, j ∈ T ∧ ∃ u ∈ T, u ∈ ν j) := by sorry
