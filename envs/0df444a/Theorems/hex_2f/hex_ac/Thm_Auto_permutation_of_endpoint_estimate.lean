-- Prove2me | Theorems.hex_2f.hex_ac.Thm_Auto_permutation_of_endpoint_estimate
-- name    : Auto.permutation_of_endpoint_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:38:52.433425+00:00
-- url     : https://prove2.me/theorems/2facf8fc-0616-58ae-b522-efa25efafb2b
-- title:
--   Auto: permutation of endpoint estimate
-- statement:
--   **Proposition (Permutation of the endpoint estimate).**
--
--   Let $n\ge 2$, let $\pi$ be a permutation of $[n)$, and let $J\ge 1$ and $0<t_0<\cdots<t_J$. For
--   real-valued Schwartz functions $(f_i)_{i\in[n)}$,
--
--   $$
--   \sum_{j\in[J)}\|A_{t_{j+1}}(\mathbf 1_{[0,1]},\mathbf f)-A_{t_j}(\mathbf 1_{[0,1]},\mathbf f)\|_2^2
--   \le C_{\text{Main twisted theorem}}J^{1-2^{2-n}}
--   \prod_{i\in[n)}\|f_i\|_{2^{\pi(i)+\min(n-\pi(i),2)}}^2.
--   $$
--
--   For the displayed named constants, see `Auto.aux_main_twisted_theorem`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2315-L2348
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2315-L2348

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

theorem Auto.permutation_of_endpoint_estimate {n : ℕ} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin n)) (J : ℕ) (hJ : 0 < J)
    (t : Fin (J + 1) → ℝ) (ht : StrictMono t) (htpos : ∀ j, 0 < t j)
    (f : Fin n → SchwartzMap (rteRealVector n) ℝ) :
    endpointEnergy J t unitIntervalKernel (fun i x ↦ f i x) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 666) *
        ENNReal.ofReal ((J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℝ) + 2))) *
          ∏ i, eLpNorm (f i) (mainEndpointExponent n (π i)) volume ^ 2 := by sorry
