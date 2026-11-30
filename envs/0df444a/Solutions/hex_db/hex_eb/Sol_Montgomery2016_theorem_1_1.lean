-- Prove2me | solution 1 for Montgomery2016.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:45.177197+00:00
-- url     : https://prove2.me/submissions/06b6a0d9-8da3-46dc-80c1-b28da9db49b7

module
public import Mathlib
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
public import Definitions.hex_4a.hex_d2.Def_MontgomerySolution
public import Theorems.hex_a1.hex_75.Thm_Montgomery2016_isFracCliqueDecomp_of_load
public import Theorems.hex_14.hex_0d.Thm_Montgomery_exists_fracDecomp


set_option autoImplicit true
@[expose] public section
public section
open Montgomery2016
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace Montgomery2016
theorem _root_.solution (r n : ℕ) (hr : 3 ≤ r) (G : SimpleGraph V) [DecidableRel G.Adj]
    (part : V → Fin r) (hG : IsPartite G part) (hn : ∀ i, #{v | part v = i} = n)
    (hdiv : IsKrDivisible G part)
    (hdeg : ∀ v j, j ≠ part v → (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) * n ≤ degTo G part v j) :
    ∃ w, IsFracCliqueDecomp G r w := by
  have hD : Montgomery.Dense G part n (1 / (10 ^ 6 * (r : ℝ) ^ 3)) :=
    { partite := hG
      card_part := hn
      deg := hdeg
      δ_nonneg := by positivity }
  obtain ⟨w, h0, h1⟩ := Montgomery.exists_fracDecomp hr hD hdiv
  exact ⟨w, isFracCliqueDecomp_of_load h0 h1⟩
end Montgomery2016
