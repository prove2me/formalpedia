-- Prove2me | solution 2 for DensityHalesJewett.Subspace.composeLine_idxFun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:28:40.224587+00:00
-- url     : https://prove2.me/submissions/29a49558-e2b4-4f08-9b0f-23a73ae4106f

module
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
public import Mathlib.Data.Finite.Prod
public import Mathlib.Data.Finite.Sum
public import Definitions.hex_66.hex_ac.Def_DensityHalesJewett_Canonization
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.Subspace
variable {α η θ ι : Type*}
theorem solution (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    (composeLine V l).idxFun = wordMap V l.idxFun := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
