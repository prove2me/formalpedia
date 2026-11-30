-- Prove2me | Theorems.hex_48.hex_38.Thm_Nikodym_LowerBound_PrivateFamily_exists_component
-- name    : Nikodym.LowerBound.PrivateFamily.exists_component
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:47:42.543335+00:00
-- url     : https://prove2.me/theorems/48385630-f07e-5110-870b-6ff1e256fa92
-- title:
--   Private Family: exists component
-- statement:
--   Blueprint C06 + C07: assigning the lines of a private family among the components of a proper
--   cut and selecting a component. Given a prime `I` of quotient dimension at least two containing
--   every line of the private family `P`, and a polynomial `g ∉ I` of total degree at most `T`
--   vanishing on every line of `P`, there are a prime component `J` of `I + (g)`, of quotient
--   dimension `quotDim I - 1` and positive degree, and a nonempty finset `s` of indices whose lines
--   lie on `J`, such that `L · deg J ≤ #s · (T · deg I)` where `L = Fintype.card E`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Components.lean#L66-L93
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Components.lean#L66-L93

import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_f3.hex_2f.Def_Nikodym_LowerBound_Arithmetic_WeightedSelection
import Definitions.hex_6a.hex_c8.Def_Nikodym_LowerBound_Counting_Components
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
open Nikodym.LowerBound.PrivateFamily
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] {E : Type*} [Fintype E] [Algebra F K] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.exists_component (H : AlgebraInterface K d)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime) (hk : 2 ≤ quotDim I)
    (hIP : ∀ e, I ≤ P.lineIdeal (K := K) e) [Nonempty E]
    {g : MvPolynomial (Fin d) K} {T : ℕ} (hgI : g ∉ I) (hgT : g.totalDegree ≤ T)
    (hg : ∀ e, g ∈ P.lineIdeal (K := K) e) :
    ∃ (J : Ideal (MvPolynomial (Fin d) K)) (s : Finset E),
      J.IsPrime ∧ quotDim J + 1 = quotDim I ∧ 0 < degree J ∧
      s.Nonempty ∧ (∀ e ∈ s, J ≤ P.lineIdeal (K := K) e) ∧
      Fintype.card E * degree J ≤ #s * (T * degree I) := by sorry
