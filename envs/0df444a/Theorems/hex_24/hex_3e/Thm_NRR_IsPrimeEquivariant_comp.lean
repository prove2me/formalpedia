-- Prove2me | Theorems.hex_24.hex_3e.Thm_NRR_IsPrimeEquivariant_comp
-- name    : NRR.IsPrimeEquivariant.comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:11:29.361138+00:00
-- url     : https://prove2.me/theorems/243efdb9-5365-5c1a-b700-648616b082a0
-- title:
--   Is Prime Equivariant: comp
-- statement:
--   The Is Prime Equivariant construction uses the comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L28-L38
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L28-L38

import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}

theorem NRR.IsPrimeEquivariant.comp
    [MulAction (PrimeSymmetry hp) X]
    [MulAction (PrimeSymmetry hp) Y]
    [MulAction (PrimeSymmetry hp) Z]
    {f : X → Y} {g : Y → Z}
    (hg : IsPrimeEquivariant (hp := hp) g)
    (hf : IsPrimeEquivariant (hp := hp) f) :
    IsPrimeEquivariant (hp := hp) (g ∘ f) := by sorry
