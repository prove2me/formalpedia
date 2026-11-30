-- Prove2me | Theorems.hex_23.hex_f8.Thm_Auto_vanishingKernelIntegral
-- name    : Auto.vanishingKernelIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:04.52917+00:00
-- url     : https://prove2.me/theorems/23f889dc-f5f6-4e42-8b91-857ef028c614
-- title:
--   Auto: vanishing Kernel Integral
-- statement:
--   **Proposition (vanishing kernel integral).**
--
--   Let $\gamma=(n,w,a)\in \Gamma$.
--   For every $i\in [n)$,
--
--   $$
--       \|\mathbf{M}(\gamma,H_\gamma,i)\|_{{\rm M}(n)}=0.
--   $$
--
--   In particular, $\mathrm{VanishingDiagonal}(n,1)$ holds.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L865-L873
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L865-L873

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.vanishingKernelIntegral (n : ℕ) (hn : 1 ≤ n) :
    (∀ (γ : GeometricParameters n), γ.k = n → ∀ i : Fin γ.k,
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
        (sandwichKernel γ (hMultiplier γ) i) = 0) ∧
      VanishingDiagonal n n 1 hn le_rfl (by norm_num) := by sorry
