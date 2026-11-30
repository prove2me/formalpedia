-- Prove2me | Theorems.hex_42.hex_26.Thm_NRR_PrimeSymmetry_smulParamProd_mul
-- name    : NRR.PrimeSymmetry.smulParamProd_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:25:30.784431+00:00
-- url     : https://prove2.me/theorems/42261998-83ad-56a5-b676-c0630ade822d
-- title:
--   Prime Symmetry: smul Param Prod mul
-- statement:
--   The Prime Symmetry construction uses the smul Param Prod mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L88-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L88-L94

import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}

theorem NRR.PrimeSymmetry.smulParamProd_mul
    [MulAction (PrimeSymmetry hp) X]
    (g h : PrimeSymmetry hp) (z : P × X) :
    PrimeSymmetry.smulParamProd (hp := hp) (g * h) z =
      PrimeSymmetry.smulParamProd (hp := hp) g
        (PrimeSymmetry.smulParamProd (hp := hp) h z) := by sorry
