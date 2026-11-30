-- Prove2me | Theorems.hex_02.hex_d8.Thm_Auto_positivityM_nonnegative
-- name    : Auto.positivityM_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:27:11.031582+00:00
-- url     : https://prove2.me/theorems/02d81428-15af-5dc0-a28d-296ae6f3484c
-- title:
--   Auto: positivity M nonnegative
-- statement:
--   **Proposition (Positivity).**
--
--   Let $1\le k\le n$ and $i\in [k)$. Let $\tilde{M}\in W_0((\mathbb{R}^2)^{k-1})$ be nonnegative
--   and let $\phi\in W_0(\mathbb{R})$ be real valued. Define for $y\in (\mathbb{R}^2)^k$,
--
--   $$
--       M(y)=\tilde{M}(y_{[k)\setminus i}) \phi^{\otimes 2}(y_{i}).
--   $$
--
--   Then $M\in W_0((\mathbb{R}^2)^k)$ and for all $\mathbf{F}\in {\mathfrak{F}}$,
--
--   $$
--       \Lambda_k(M)(\mathbf{F})\ge 0.
--   $$
--
--   See also `Auto.positivityM_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2152-L2193
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2152-L2193

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.positivityM_nonnegative
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin k) (tildeM : MKernel (k - 1)) (htildeM : MemW0 tildeM)
    (htildeM_nonneg : ∀ y, 0 ≤ tildeM y) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    0 ≤ prismForm n k hk hkn (tensorSquareExtension k hk i tildeM phi) (fun a z => F a z) := by sorry
