-- Prove2me | Theorems.hex_28.hex_ab.Thm_Nikodym_LowerBound_quotDim_le_of_pow_idealOfVars_le_tangentIdeal_sup
-- name    : Nikodym.LowerBound.quotDim_le_of_pow_idealOfVars_le_tangentIdeal_sup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:02.919942+00:00
-- url     : https://prove2.me/theorems/28ab2b73-445e-4c84-afd8-4d88c5fd8fe0
-- title:
--   Lower Bound: quot Dim le of pow ideal Of Vars le tangent Ideal sup
-- statement:
--   Blueprint J01: **the parameters of the tangent cone bound the height of `𝔪 / I`.** If `I` is a
--   prime ideal contained in `𝔪`, and `y₁, …, yₛ` are linear forms with
--   `𝔪 ^ N ≤ tangentIdeal I ⊔ (y₁, …, yₛ)`, then `quotDim I ≤ s`.
--
--   Proof: taking homogeneous components, `𝔪 ^ N ≤ J₀ ⊔ 𝔪 ^ (N + 1)` with `J₀ := I ⊔ (y)`; Nakayama
--   gives `ρ ≡ 1 (mod 𝔪)` with `ρ 𝔪 ^ N ≤ J₀`, so `𝔪` is a minimal prime over `J₀`. In `P ⧸ I` the
--   maximal ideal `𝔪 / I` is then minimal over the `s` classes of the `yᵢ`, so its height is at most
--   `s` by Krull's height theorem, and this height is `dim (P ⧸ I)` by A01.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LocalParameters.lean#L163-L235
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LocalParameters.lean#L163-L235

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.quotDim_le_of_pow_idealOfVars_le_tangentIdeal_sup (I : Ideal (MvPolynomial (Fin d) K))
    [I.IsPrime] (hI : I ≤ idealOfVars (Fin d) K) {s N : ℕ} {y : Fin s → MvPolynomial (Fin d) K}
    (hy : ∀ i, (y i).IsHomogeneous 1)
    (hN : idealOfVars (Fin d) K ^ N ≤ tangentIdeal I ⊔ Ideal.span (Set.range y)) :
    quotDim I ≤ s := by sorry
