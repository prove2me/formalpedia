-- Prove2me | Theorems.hex_04.hex_f6.Thm_GaussRepeaterNoGo_repeater_block_record_simulation
-- name    : GaussRepeaterNoGo.repeater_block_record_simulation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T07:33:58.282068+00:00
-- url     : https://prove2.me/theorems/04f616ec-4f03-5c49-a32b-b428e5b1b9bc
-- title:
--   Block-level pure-loss simulation of Gaussian repeater codes with a forward record
-- statement:
--   Consider a Gaussian repeater instrument $R$ and the pure-loss channel $A$ with the product transmissivity of the chain. Fix an $n$-use entanglement-transmission code for $R$ of logical dimension $d>0$ and error $0<\delta<1$. The pure-loss simulation with a forward record admits a probability density $p(x)$ and an integrable unnormalized success score $f(x)$ with $\int f\ge1-\delta$. Almost every record admits nonnegative filter weights $h_i(x)$ and diagonal response vectors $a_i(x)$ in a separable Hilbert space such that $\sum_i h_i(x)^2=d$, $\|a_i(x)\|\le1$, and
--   $$f(x)\le p(x)\left\|\frac1d\sum_i h_i(x)a_i(x)\right\|^2.$$
--   The score is nonpositive on zero-density records. On a positive-density record, removing the filter gives an ordinary $n$-use code for $A$ whenever the squared unfiltered overlap reaches its target $1-\varepsilon$, with the same logical dimension. The encoding uses the operational code and instrument definitions from the repeater theorem. The block-level statement separates the Gaussian trace-class simulation from the general selection and coding argument.
-- source:
--   https://arxiv.org/html/2606.05097v2, proof of Theorem 1, pure-loss simulation; https://arxiv.org/abs/quant-ph/9809010, forward encoder filters

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_ec.hex_89.Def_GaussRepeaterNoGo_Bosonic
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity
import Definitions.hex_ae.hex_5d.Def_GaussRepeaterNoGo_RepeaterChain

open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

open MeasureTheory
open QAlgorithms.RealRegisters (Hilbert)

namespace GaussRepeaterNoGo

theorem repeater_block_record_simulation (N s : ℕ) (γ : Fin (s + 2) → ℝ) (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1)
    (K : ℕ) (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hR : IsGaussianRepeaterChain N s γ K R)
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) (hA : IsPureLoss N (∏ k, γ k) A) :
    ∀ n d δ, 0 < d → 0 < δ → δ < 1 → IsCode R n d δ →
      ∃ (p f : (Fin n → Fin K → ℝ) → ℝ)
        (a : (Fin n → Fin K → ℝ) → Fin d → Hilbert ℕ) (h : (Fin n → Fin K → ℝ) → Fin d → ℝ),
        Integrable p ∧ Integrable f ∧ (∫ x, p x) = 1 ∧ 1 - δ ≤ ∫ x, f x ∧
        (∀ᵐ x, 0 ≤ p x ∧ (p x = 0 → f x ≤ 0)) ∧
        (∀ᵐ x, (∀ i, ‖a x i‖ ≤ 1) ∧ (∀ i, 0 ≤ h x i) ∧ (∑ i, (h x i)^2 = (d : ℝ)) ∧
          f x ≤ p x * (‖∑ i, h x i • a x i‖ / d)^2) ∧
        (∀ x, 0 < p x → ∀ ε > 0, (1 - ε) * (d : ℝ)^2 ≤ ‖∑ i, a x i‖^2 → IsCode (fun _ : Fin 0 → ℝ => A) n d ε) := by sorry

end GaussRepeaterNoGo
