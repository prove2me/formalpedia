-- Prove2me | Theorems.hex_08.hex_18.Thm_Helfgott_totient_mul_sum_units_book
-- name    : Helfgott.totient_mul_sum_units_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T08:35:03.259601+00:00
-- url     : https://prove2.me/theorems/08180ef6-e5c0-5050-a558-5ccaf5fda26d
-- title:
--   Bombieri identity at modulus q (book form)
-- statement:
--   Bombieri 恒等式（模 q 层面）：φ(q)·Σ_{b ∈ (Z/q)⁎} |S(b/q+β)|² = Σ_{ψ mod q} |τ(ψ)|²·|S_{ψ⁻¹}(β)|²，其中 S 是 expSum、S_ψ 是扭曲和 Schar、τ(ψ) 是 gaussSum。它由两条已证事实合成：特征 Parseval 恒等式把单位群求和转成全部 ψ 的 |Σ_b ψ(b)S(b/q+β)|²，再用「扭曲」恒等式 Σ_b ψ(b)S(b/q+β) = τ(ψ)S_{ψ⁻¹}(β) 把每一项拆成 |τ|²|S_{ψ⁻¹}|²。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/MinorArcs/Bombieri.lean, theorem totient_mul_sum_units (line 124)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem totient_mul_sum_units_book {q : ℕ} [NeZero q] {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ) :
    (q.totient : ℝ) * ∑ b ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, ‖expSum a (((((b.val : ℝ) / (q : ℝ) + β : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2 = ∑ ψ : DirichletCharacter ℂ q, ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 * ‖Schar ψ⁻¹ a β‖ ^ 2 := by
  sorry

end Helfgott
