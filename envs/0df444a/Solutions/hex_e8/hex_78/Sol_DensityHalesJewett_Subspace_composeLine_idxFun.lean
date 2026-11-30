-- Prove2me | solution 1 for DensityHalesJewett.Subspace.composeLine_idxFun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:33.332783+00:00
-- url     : https://prove2.me/submissions/1d8a6e91-e4c6-4eea-bc4f-b9a6e328511c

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
namespace DensityHalesJewett.Subspace
theorem _root_.solution (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    (composeLine V l).idxFun = wordMap V l.idxFun :=
  rfl
end DensityHalesJewett.Subspace
