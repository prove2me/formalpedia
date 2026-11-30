-- Prove2me | Theorems.hex_30.hex_11.Thm_Erdos274_card_orbit_inf_mul_relIndex
-- name    : Erdos274.card_orbit_inf_mul_relIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:42:31.573475+00:00
-- url     : https://prove2.me/theorems/301132e8-63d2-519b-98bf-4e82858bfda4
-- title:
--   Erdos274: card orbit inf mul rel Index
-- statement:
--   **Orbit splitting identity.**  For `K ≤ G`, `L ≤ G` and a point `x`:
--   `|O_{K ⊓ L}(x)| · [K : K ⊓ L] = [K_x : K_x ⊓ L] · |O_K(x)|`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L86-L93
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L86-L93

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]

theorem Erdos274.card_orbit_inf_mul_relIndex (K L : Subgroup G) (x : Ω) :
    (orbit (K ⊓ L : Subgroup G) x).ncard * L.relIndex K =
      L.relIndex (stabilizer G x ⊓ K) * (orbit K x).ncard := by sorry
