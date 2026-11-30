-- Prove2me | Theorems.hex_0f.hex_ed.Thm_Erdos274_mass_le_ncard_iUnion_orbit
-- name    : Erdos274.mass_le_ncard_iUnion_orbit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:11.949342+00:00
-- url     : https://prove2.me/theorems/0fed907f-dc7b-4e2d-bcd9-d725f69d6486
-- title:
--   Erdos274: mass le ncard i Union orbit
-- statement:
--   **Lemma O (orbit union bound)**, along a prime-normal chain.  If `G` acts on
--   the finite set `Ω`, `Kᵢ ≤ H`, and each `|Oᵢ| = |Kᵢ • ωᵢ|` is coprime to
--   `|H ⊓ G_x|` for every `x ∈ Oᵢ`, then the divisor mass of the `|Oᵢ|` is at most
--   `|⋃ Oᵢ|`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L485-L495
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L485-L495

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

theorem Erdos274.mass_le_ncard_iUnion_orbit [Finite G] [Finite Ω] {H : Subgroup G}
    (c : Subgroup.PrimeNormalChain H) :
    ∀ (κ : Type w) [Fintype κ] (ω : κ → Ω) (K : κ → Subgroup G), (∀ i, K i ≤ H) →
      (∀ i, ∀ x ∈ orbit (K i) (ω i), Nat.Coprime (orbit (K i) (ω i)).ncard
        (Nat.card (H ⊓ stabilizer G x : Subgroup G))) →
      mass (univ.biUnion fun i ↦ ((orbit (K i) (ω i)).ncard).divisors) ≤
        (⋃ i, orbit (K i) (ω i)).ncard := by sorry
