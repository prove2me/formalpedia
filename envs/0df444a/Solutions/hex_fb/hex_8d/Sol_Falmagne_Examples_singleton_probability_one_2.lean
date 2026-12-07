-- Prove2me | solution 2 for Falmagne.Examples.singleton_probability_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:46:51.074933+00:00
-- url     : https://prove2.me/submissions/3d9561b4-e967-4518-85ba-d7d539a1257c

module
public import Definitions.hex_5f.hex_ad.Def_EconomicsNextProof_Conservation
public import Definitions.hex_89.hex_55.Def_EconomicsNextProof_Representation
public import Definitions.hex_44.hex_e9.Def_EconomicsNextProof_Falmagne
public import Definitions.hex_ac.hex_36.Def_EconomicsNextProof_Examples
set_option autoImplicit true
@[expose] public section
public section
open Falmagne Falmagne.Examples
open Finset EconomicsNextProof
theorem solution :
    rankingChoice singletonRanking {(0 : Fin 1)} 0 = 1 := by 
  first | rfl | exact map_one _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
