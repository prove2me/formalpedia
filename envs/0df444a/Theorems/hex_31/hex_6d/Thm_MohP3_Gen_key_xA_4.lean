-- Prove2me | Theorems.hex_31.hex_6d.Thm_MohP3_Gen_key_xA_4
-- name    : MohP3.Gen.key_xA_4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T21:59:04.100822+00:00
-- url     : https://prove2.me/theorems/316de20e-d264-4f3d-b7df-f4fbe968a818
-- title:
--   Gen: key x A 4
-- statement:
--   The `x`-closure identity for the generator `hh 4`.
--
--   Source: https://github.com/GrgAakash/moh-p3-set-theoretic-complete-intersection/blob/abbdac729c91a6c7784a3dd15ff6828f2ce6e7fc/MohP3/GenClosure.lean#L236-L242
-- source:
--   https://github.com/GrgAakash/moh-p3-set-theoretic-complete-intersection/blob/abbdac729c91a6c7784a3dd15ff6828f2ce6e7fc/MohP3/GenClosure.lean#L236-L242

module
public import Definitions.hex_f4.hex_08.Def_MohP3_Generic
public import Definitions.hex_2b.hex_56.Def_MohP3_GenClosure
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MohP3 MohP3.Gen
variable {A : Type*} [CommRing A]
variable (x y z : A)

theorem MohP3.Gen.key_xA_4 :
    (18 : A) * (x * hh x y z 4) =
      (∑ j, qxA y 4 j * hh x y z j) + ∑ j, wxA x y z 4 j * ff x y z j := by sorry
