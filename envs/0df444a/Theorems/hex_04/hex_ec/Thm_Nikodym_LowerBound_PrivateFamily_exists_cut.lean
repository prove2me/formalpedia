-- Prove2me | Theorems.hex_04.hex_ec.Thm_Nikodym_LowerBound_PrivateFamily_exists_cut
-- name    : Nikodym.LowerBound.PrivateFamily.exists_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:51:58.735513+00:00
-- url     : https://prove2.me/theorems/04ec4843-2e38-4c78-8b84-5df3b62a745e
-- title:
--   Private Family: exists cut
-- statement:
--   Blueprint C04: a proper low-degree polynomial containing the family. Let `I` be prime of
--   quotient dimension `k ≥ 1` and degree `Δ`, contained in every line ideal of the private family
--   `P` of `L = Fintype.card E > 0` lines, and let `8 d² ≤ r ≤ q` with `8 d² Δ q^k < r L`. Then there
--   is `g ∉ I` of total degree at most `T = r (q - 1) - 1` lying in every `λ_e`, with
--   `I + (g) ≠ P_d`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/InterpolationCut.lean#L75-L114
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/InterpolationCut.lean#L75-L114

import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
import Definitions.hex_b0.hex_0b.Def_Nikodym_LowerBound_Hilbert_Gap
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable {E : Type*} [Fintype E]
open Nikodym.LowerBound.PrivateFamily

theorem Nikodym.LowerBound.PrivateFamily.exists_cut (H : AlgebraInterface K d) (P : PrivateFamily F d E)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime) (hd : 2 ≤ d) (hk : 1 ≤ quotDim I)
    (hIP : ∀ e, I ≤ P.lineIdeal (K := K) e) [Nonempty E] {r : ℕ}
    (hr : 8 * d ^ 2 ≤ r) (hrq : r ≤ Fintype.card F)
    (hL : 8 * d ^ 2 * (degree I * Fintype.card F ^ quotDim I) < r * Fintype.card E) :
    ∃ g : MvPolynomial (Fin d) K, g ∉ I ∧ g.totalDegree ≤ r * (Fintype.card F - 1) - 1 ∧
      (∀ e, g ∈ P.lineIdeal (K := K) e) ∧ I ⊔ Ideal.span {g} ≠ ⊤ := by sorry
