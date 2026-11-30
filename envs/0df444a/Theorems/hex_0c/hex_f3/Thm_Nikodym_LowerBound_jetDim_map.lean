-- Prove2me | Theorems.hex_0c.hex_f3.Thm_Nikodym_LowerBound_jetDim_map
-- name    : Nikodym.LowerBound.jetDim_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:10:29.903367+00:00
-- url     : https://prove2.me/theorems/0cf3242f-398a-50be-bff8-18503e84914b
-- title:
--   Lower Bound: jet Dim map
-- statement:
--   Blueprint TR6: the jet dimension is invariant under base change.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L409-L411
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L409-L411

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')

theorem Nikodym.LowerBound.jetDim_map (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) {r : ℕ} (hr : 1 ≤ r) :
    jetDim (I.map ι) (fun i ↦ algebraMap K K' (x i)) r = jetDim I x r := by sorry
