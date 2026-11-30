-- Prove2me | Theorems.hex_25.hex_69.Thm_NUS_exists_indep_family
-- name    : NUS.exists_indep_family
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:28:21.932304+00:00
-- url     : https://prove2.me/theorems/2569f6d6-60de-4bc6-aec1-0926765d12d7
-- title:
--   NUS: exists indep family
-- statement:
--   From a spanning family whose span has dimension at least `d`, one can select `d`
--   members forming a linearly independent family.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L87-L110
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L87-L110

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.exists_indep_family {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ι : Type*} (g : ι → V) (d : ℕ)
    (hd : d ≤ Module.finrank F (Submodule.span F (Set.range g))) :
    ∃ t : Fin d → ι, LinearIndependent F (fun j => g (t j)) := by sorry
