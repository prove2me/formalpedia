-- Prove2me | Theorems.hex_31.hex_7d.Thm_NUS_exists_easy_configuration_family
-- name    : NUS.exists_easy_configuration_family
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:25:22.555424+00:00
-- url     : https://prove2.me/theorems/317d1946-80d7-45e5-9d15-02c7f9a81764
-- title:
--   NUS: exists easy configuration family
-- statement:
--   An easy-label set of size at least two can itself be presented as a common-cut
--   family.  A derangement `π` of the labels sends `j` to the configuration
--   `(j,{i,π(j)})`.  Hitting such a configuration necessarily selects the easy label
--   `j`; the distinguished elements and types are both injective.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1521-L1572
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1521-L1572

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.exists_easy_configuration_family {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (E : Finset V) (hi : i ∉ E) (hE : 2 ≤ E.card) :
    ∃ F : Finset (Configuration V),
      F.card = E.card ∧
      Set.InjOn Configuration.j (F : Set (Configuration V)) ∧
      Set.InjOn Configuration.τ (F : Set (Configuration V)) ∧
      ∀ (T : Finset V) (c : Configuration V), c ∈ F → Hits T c →
        ∃ j ∈ T, j ∈ E := by sorry
