-- Prove2me | solution 1 for Komlos.Icc_neg_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:17:01.784791+00:00
-- url     : https://prove2.me/submissions/979acfde-888c-4d48-9612-bd6e009a3082

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M : ℕ) :
    Icc (-(M + 1 : ℤ)) (M + 1) = insert (-(M + 1 : ℤ)) (insert (M + 1 : ℤ) (Icc (-(M : ℤ)) M)) := by
  grind
end Komlos
