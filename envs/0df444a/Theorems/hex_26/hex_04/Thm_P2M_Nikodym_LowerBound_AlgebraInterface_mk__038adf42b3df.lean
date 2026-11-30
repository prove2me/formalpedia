-- Prove2me | Theorems.hex_26.hex_04.Thm_P2M_Nikodym_LowerBound_AlgebraInterface_mk__038adf42b3df
-- name    : P2M_Nikodym_LowerBound_AlgebraInterface_mk__038adf42b3df
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:23.884307+00:00
-- url     : https://prove2.me/theorems/26043360-0b4b-4bcb-b06b-5b9888e96814
-- title:
--   P2 M Nikodym Lower Bound Algebra Interface mk  038adf42b3df: P2 M Nikodym Lower Bound Algebra Interface mk  038adf42b3df
-- statement:
--   Build an `AlgebraInterface` from the three genuine input theorems A08, J02, B03; the curve
--   base case C08 is supplied by `eq_lineIdeal_of_le_of_quotDim_le_one`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L340-L354
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L340-L354

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.AlgebraInterface
variable (K)
variable {K}

theorem P2M_Nikodym_LowerBound_AlgebraInterface_mk__038adf42b3df (h1 : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → ∀ t : ℕ,
      hilbert I t ≤ degree I * (t + quotDim I).choose (quotDim I))
    (h2 : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → ∀ x : Fin d → K,
      I ≤ pointIdeal x → ∀ r : ℕ, 1 ≤ r → (r + quotDim I - 1).choose (quotDim I) ≤ jetDim I x r)
    (h3 : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → 2 ≤ quotDim I →
      ∀ (g : MvPolynomial (Fin d) K) (T : ℕ), g ∉ I → g.totalDegree ≤ T →
      I ⊔ Ideal.span {g} ≠ ⊤ →
      ∃ S : Finset (Ideal (MvPolynomial (Fin d) K)),
        (∀ J ∈ S, J.IsPrime) ∧ (∀ J ∈ S, I ⊔ Ideal.span {g} ≤ J) ∧
        (∀ J ∈ S, quotDim J + 1 = quotDim I) ∧ (∀ J ∈ S, 0 < degree J) ∧
        (∑ J ∈ S, degree J) ≤ T * degree I ∧
        (∀ Q : Ideal (MvPolynomial (Fin d) K), Q.IsPrime → I ⊔ Ideal.span {g} ≤ Q →
          ∃ J ∈ S, J ≤ Q)) :
    AlgebraInterface K d := by sorry

alias «Nikodym».«LowerBound».«AlgebraInterface».«mk'» := P2M_Nikodym_LowerBound_AlgebraInterface_mk__038adf42b3df
