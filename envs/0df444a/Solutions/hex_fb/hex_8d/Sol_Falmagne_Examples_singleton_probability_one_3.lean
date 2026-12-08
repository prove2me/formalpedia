-- Prove2me | solution 3 for Falmagne.Examples.singleton_probability_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:32:49.592312+00:00
-- url     : https://prove2.me/submissions/a85b096e-ec48-47e2-8be1-6dbd3b09c69d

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
