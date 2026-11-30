-- Prove2me | solution 1 for KrohnRhodes.card_lt_of_proper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:06:35.908673+00:00
-- url     : https://prove2.me/submissions/b4573430-8c7a-4d5c-9af0-3234acd7ff4d

module
public import Definitions.hex_84.hex_46.Def_KrohnRhodes_Defs
public import Mathlib
public import Definitions.hex_e8.hex_9f.Def_KrohnRhodes_Foundations_WreathProduct
public import Definitions.hex_44.hex_2e.Def_KrohnRhodes_Foundations_LocalDivisor
public import Definitions.hex_f6.hex_51.Def_KrohnRhodes_Foundations_ConstantMaps
public import Definitions.hex_0a.hex_c8.Def_KrohnRhodes_Foundations_Division
public import Definitions.hex_dd.hex_f2.Def_KrohnRhodes_Foundations_MonoidWreathBridge
public import Definitions.hex_1e.hex_6b.Def_KrohnRhodes_Foundations_KrasnerKaloujnine
public import Definitions.hex_33.hex_ca.Def_KrohnRhodes_FactorTower
public import Definitions.hex_d6.hex_e7.Def_KrohnRhodes_PrimeDecomposition
public import Theorems.hex_77.hex_74.Thm_KrohnRhodes_MonoidDivides_trans


set_option autoImplicit true
@[expose] public section
public section
set_option linter.unusedFintypeInType false
open KrohnRhodes
open Green
namespace KrohnRhodes
theorem _root_.solution {M : Type} [Monoid M] [Finite M] {N : Submonoid M}
    (hN : N ≠ ⊤) : Nat.card ↥N < Nat.card M := by
  have hssub : (N : Set M) ⊂ Set.univ :=
    Set.ssubset_univ_iff.mpr fun h =>
      hN (SetLike.coe_set_eq.mp (h.trans Submonoid.coe_top.symm))
  have hlt := Set.Finite.card_lt_card Set.finite_univ hssub
  rwa [Nat.card_univ] at hlt
end KrohnRhodes
