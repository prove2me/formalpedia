-- Prove2me | solution 1 for DensityHalesJewett.Subspace.mapLine_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:21.959806+00:00
-- url     : https://prove2.me/submissions/a8ed5a5a-c3dd-48e5-ae2b-77077bc5b05d

module
public import Definitions.hex_ad.hex_56.Def_DensityHalesJewett_Word
public import Mathlib.Logic.Equiv.Fin.Basic
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace

set_option autoImplicit true
@[expose] public section
public section
open Finset Function
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.Subspace
variable {η α ι : Type*}
namespace DensityHalesJewett.Subspace
theorem _root_.solution [Fintype (η → α)] [DecidableEq (ι → α)]
    [Nontrivial α] (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η)
    (a : α) : mapLine V l a = V (l a) :=
  composeLine_apply V l a
end DensityHalesJewett.Subspace
