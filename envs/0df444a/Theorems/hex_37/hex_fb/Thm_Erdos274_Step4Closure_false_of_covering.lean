-- Prove2me | Theorems.hex_37.hex_fb.Thm_Erdos274_Step4Closure_false_of_covering
-- name    : Erdos274.Step4Closure.false_of_covering
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:03.257023+00:00
-- url     : https://prove2.me/theorems/37fbaca0-2489-4e6e-b9eb-4f83335ad4fd
-- title:
--   Step4 Closure: false of covering
-- statement:
--   **The step-4 closure at a general prime.**  If every non-universal local
--   index is divisible by `p` or by `q^{ord_p q}` for a prime `q < p`, and
--   `Π_p·(S_p + 1/(p−1)) < 1`, there is no non-universal part: the hypotheses
--   are the setting (`p` the largest prime of `|G|`, distinct non-universal
--   indices, one of them) and (CB).
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Closure.lean#L165-L303
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Closure.lean#L165-L303

module
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Closure
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight SevenJoin PrimeOrder
open scoped ENNReal NNReal
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
omit [Fintype G]

theorem Erdos274.Step4Closure.false_of_covering [Finite G] [Group.IsSolvable G] [F.Normal] {p : ℕ}
    [hp : Fact p.Prime]
    (hpG : p ∣ Nat.card G) (hG : ∀ q, q.Prime → q ∣ Nat.card G → q ≤ p)
    (hdist : Set.InjOn (fun j ↦ (C.parts j).index) (nonUniv C F))
    (hne : (nonUniv C F).Nonempty)
    (hCB : ∀ j ∈ nonUniv C F, p ∣ loc C F j ∨
      ∃ q, q.Prime ∧ q < p ∧ q ^ ordMod p q ∣ loc C F j)
    (hcrit : piBelow p * (sOrd p + 1 / ((p : ℚ) - 1)) < 1) : False := by sorry
