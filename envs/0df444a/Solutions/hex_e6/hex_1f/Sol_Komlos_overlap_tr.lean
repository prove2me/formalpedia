-- Prove2me | solution 1 for Komlos.overlap_tr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:43:57.20937+00:00
-- url     : https://prove2.me/submissions/c0e6cc6e-5bb4-4271-9a5b-d28c2b2e005c

module
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Theorems.hex_2d.hex_6b.Thm_Komlos_tr_inf


set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution [AddCommGroup E] (u : E) (P Q : E →₀ ℝ) :
    overlap (tr u P) (tr u Q) = overlap P Q := by
  rw [overlap, tr_inf, mass_tr, overlap]
end Komlos
