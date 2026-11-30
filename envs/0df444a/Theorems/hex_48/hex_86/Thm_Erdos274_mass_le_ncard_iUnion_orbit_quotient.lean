-- Prove2me | Theorems.hex_48.hex_86.Thm_Erdos274_mass_le_ncard_iUnion_orbit_quotient
-- name    : Erdos274.mass_le_ncard_iUnion_orbit_quotient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:28:08.391378+00:00
-- url     : https://prove2.me/theorems/4886e5ef-4354-5233-bdb4-d47793a71dff
-- title:
--   Erdos274: mass le ncard i Union orbit quotient
-- statement:
--   **Lemma O, solvable form** (`SOLVABLE_HS_TRACK.md` §9.5).  In a finite
--   solvable group `G`, orbits `Oᵢ` of subgroups `Kᵢ` on `G ⧸ X` whose sizes are
--   coprime to `|X|` satisfy `Σ_{d ∣ some |Oᵢ|} φ(d) ≤ |⋃ Oᵢ|`.  With `X = 1` this is
--   BFF's Lemma IV for solvable groups (Sun 2004, Thm 3.1).  Mathlib's `G ⧸ X` is
--   left cosets; the track's right-coset form `X∖G` follows by inversion (see the
--   module docstring).
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L512-L520
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/OrbitUnionBound.lean#L512-L520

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

theorem Erdos274.mass_le_ncard_iUnion_orbit_quotient [Finite G] [Group.IsSolvable G]
    (X : Subgroup G) {κ : Type w} [Fintype κ] (ω : κ → G ⧸ X) (K : κ → Subgroup G)
    (hcop : ∀ i, Nat.Coprime (orbit (K i) (ω i)).ncard (Nat.card X)) :
    mass (univ.biUnion fun i ↦ ((orbit (K i) (ω i)).ncard).divisors) ≤
      (⋃ i, orbit (K i) (ω i)).ncard := by sorry
