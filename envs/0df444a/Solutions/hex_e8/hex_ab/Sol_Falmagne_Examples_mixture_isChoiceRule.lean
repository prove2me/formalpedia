-- Prove2me | solution 1 for Falmagne.Examples.mixture_isChoiceRule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T02:31:59.546176+00:00
-- url     : https://prove2.me/submissions/42280e43-b01a-4968-b4e5-fcd51cf6d69d

module
public import Definitions.hex_5f.hex_ad.Def_EconomicsNextProof_Conservation
public import Definitions.hex_89.hex_55.Def_EconomicsNextProof_Representation
public import Definitions.hex_44.hex_e9.Def_EconomicsNextProof_Falmagne
public import Definitions.hex_ac.hex_36.Def_EconomicsNextProof_Examples
public import Theorems.hex_9c.hex_37.Thm_Falmagne_Examples_mixtureLaw_isRankingLaw
public import Theorems.hex_77.hex_ef.Thm_Falmagne_Examples_mixtureLaw_represents
public import Theorems.hex_77.hex_cf.Thm_Falmagne_represented_isChoiceRule


set_option autoImplicit true
@[expose] public section
public section
open Falmagne Falmagne.Examples
open Finset EconomicsNextProof
namespace Falmagne.Examples
theorem _root_.solution : IsChoiceRule mixtureChoice :=
  represented_isChoiceRule mixtureLaw_isRankingLaw mixtureLaw_represents
end Falmagne.Examples
