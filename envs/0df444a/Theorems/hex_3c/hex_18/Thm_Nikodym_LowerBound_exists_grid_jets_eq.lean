-- Prove2me | Theorems.hex_3c.hex_18.Thm_Nikodym_LowerBound_exists_grid_jets_eq
-- name    : Nikodym.LowerBound.exists_grid_jets_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:37:38.017086+00:00
-- url     : https://prove2.me/theorems/3c18dba7-8103-5566-9f20-c66b69f3c099
-- title:
--   Lower Bound: exists grid jets eq
-- statement:
--   Blueprint G02 (grid form): for any ideal `I`, any `r` and any jets
--   `w x ∈ Q_{I, ι x}(r)` indexed by the grid points `x : Fin d → F`, there is a single polynomial `f`
--   representing all of them.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L185-L189
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L185-L189

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
omit [Fintype F]

theorem Nikodym.LowerBound.exists_grid_jets_eq [Finite F] (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)
    (w : ∀ x : Fin d → F, MvPolynomial (Fin d) K ⧸ jetIdeal I (fun i ↦ algebraMap F K (x i)) r) :
    ∃ f : MvPolynomial (Fin d) K, ∀ x : Fin d → F,
      Ideal.Quotient.mk (jetIdeal I (fun i ↦ algebraMap F K (x i)) r) f = w x := by sorry
