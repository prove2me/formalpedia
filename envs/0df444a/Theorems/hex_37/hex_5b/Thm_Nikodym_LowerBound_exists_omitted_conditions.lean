-- Prove2me | Theorems.hex_37.hex_5b.Thm_Nikodym_LowerBound_exists_omitted_conditions
-- name    : Nikodym.LowerBound.exists_omitted_conditions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:26.184639+00:00
-- url     : https://prove2.me/theorems/375bfcb8-c68d-5dc8-9b06-7f901cae70ea
-- title:
--   Lower Bound: exists omitted conditions
-- statement:
--   Blueprint G04: if `H_I(U) < H_I(T) + ∑_{b ∈ B₀} j_{I, ι b}(r)` with `U = q (r - 1) + d (q - 1)`,
--   then there is a polynomial `g ∈ P_{d, ≤ T} \ I` lying in `I + 𝔪_{ι x} ^ r` for every grid point
--   `x ∉ B₀`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/OmittedConditions.lean#L111-L124
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/OmittedConditions.lean#L111-L124

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) (B₀ : Finset (Fin d → F)) (T : ℕ)
variable [DecidableEq (Fin d → F)]
omit [DecidableEq (Fin d → F)]

theorem Nikodym.LowerBound.exists_omitted_conditions
    (hlt : hilbert I (Fintype.card F * (r - 1) + d * (Fintype.card F - 1)) <
      hilbert I T + ∑ b ∈ B₀, jetDim I (liftPt b) r) :
    ∃ g ∈ restrictTotalDegree (Fin d) K T, g ∉ I ∧
      ∀ x : Fin d → F, x ∉ B₀ → g ∈ jetIdeal I (liftPt x) r := by sorry
