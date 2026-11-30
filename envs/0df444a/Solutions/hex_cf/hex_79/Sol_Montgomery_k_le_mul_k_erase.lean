-- Prove2me | solution 1 for Montgomery.k_le_mul_k_erase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:26:21.678722+00:00
-- url     : https://prove2.me/submissions/2acbfaab-ad88-4bc9-895d-6a30ad591151

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_5f.hex_6a.Thm_Montgomery_k_eq_sum_ext
public import Theorems.hex_b6.hex_03.Thm_Montgomery_card_ext_le

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (I : Finset (Fin r))
    {i : Fin r} (hi : i ∈ I) : (k G part I : ℝ) ≤ n * k G part (I.erase i) := by
  rw [k_eq_sum_ext hD.partite I hi]
  push_cast
  calc ∑ t ∈ cl G part (I.erase i), (#(ext G part t i) : ℝ)
      ≤ ∑ _t ∈ cl G part (I.erase i), (n : ℝ) :=
        sum_le_sum fun t _ => by exact_mod_cast card_ext_le hD t i
    _ = n * k G part (I.erase i) := by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl
end Montgomery
