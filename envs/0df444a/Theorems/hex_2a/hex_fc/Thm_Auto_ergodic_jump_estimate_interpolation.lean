-- Prove2me | Theorems.hex_2a.hex_fc.Thm_Auto_ergodic_jump_estimate_interpolation
-- name    : Auto.ergodic_jump_estimate_interpolation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:31.160132+00:00
-- url     : https://prove2.me/theorems/2afcedac-4f69-56ce-9124-39b46c70120a
-- title:
--   Auto: ergodic jump estimate interpolation
-- statement:
--   **Theorem (Ergodic jump estimate with general exponents).**
--
--   Let $n\ge2$, and let $(p_i)_{i\in[n)}$ satisfy (`exponent polytope sum`) and (`exponent polytope
--   inequalities`). Let $(X,\Sigma,\mu)$ be a measure space, let $(T_i)_{i\in[n)}$ be mutually commuting
--   measure preserving transformations, and let $(f_i)_{i\in[n)}$ be complex-valued functions with
--   $f_i\in L^{p_i}(X)$. For every $J\ge1$ and positive integers $N_0<\cdots<N_J$,
--
--   $$
--   \sum_{j\in[J)}\|M_{N_{j+1}}(\mathbf f)-M_{N_j}(\mathbf f)\|_2^2
--   \le C_{\text{Ergodic jump estimate with general exponents},n,(p_i)_{i\in[n)}}J^{1-2^{2-n}}
--   \prod_{i\in[n)}\|f_i\|_{p_i}^2,
--   $$
--
--   where
--
--   $$
--   C_{\text{Ergodic jump estimate with general exponents},n,(p_i)_{i\in[n)}}
--   =2^{2n}C_{\text{Calder 'on transference principle},n}
--   \bigl(2^{2n}C_{\text{Main twisted theorem}}\bigr)
--   =2^{8n+672}.
--   $$
--
--   For the displayed named constants, see
--   `Auto.ergodic_jump_estimate_interpolation`,
--   `Auto.calderon_transference_external`,
--   `Auto.aux_main_twisted_theorem`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5638-L5704
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5638-L5704

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.ergodic_jump_estimate_interpolation {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hsum : (∑ i, ((p i)⁻¹).toReal) = 1 / 2)
    (hlower : ∀ I : Finset (Fin n), I.Nonempty →
      (2 : ℝ) ^ I.card / (2 : ℝ) ^ (n + 1) ≤ ∑ i ∈ I, ((p i)⁻¹).toReal)
    (X : Type u) [MeasurableSpace X] (μ : Measure X)
    (S : aux_ErgodicSystem X μ n) (J : ℕ) (hJ : 0 < J)
    (N : Fin (J + 1) → ℕ) (hN : StrictMono N) (hNpos : ∀ j, 0 < N j)
    (f : Fin n → X → ℂ) (hf : ∀ i, MemLp (f i) (p i) μ) :
    aux_ergodicJumpEnergy S N f ≤
      ENNReal.ofReal (C_ergodic_jump_estimate_interpolation n p) *
        ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (p i) μ ^ 2 := by sorry
