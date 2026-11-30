-- Prove2me | Theorems.hex_3f.hex_61.Thm_Auto_aux_prism_one_integrand_eq_rankOneRaw
-- name    : Auto.aux_prism_one_integrand_eq_rankOneRaw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:31:01.514126+00:00
-- url     : https://prove2.me/theorems/3f61dcbc-772d-517c-a411-f562736d9135
-- title:
--   Auto: aux prism one integrand eq rank One Raw
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1979-L2028
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1979-L2028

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

theorem Auto.aux_prism_one_integrand_eq_rankOneRaw
    (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (K : KKernel 1)
    (hK : ∀ u : RealVector 1 × ℝ,
      K u = c * phi (u.1 0 + u.2) * phi u.2)
    (p : (RealVector 1 × RealVector 1) × RealVector (n - 1 + 1)) :
    K (p.1.2 - p.1.1, coordinateSum p.1.1 + coordinateSum p.2) *
      ∏ h : Fin 1 → Fin 2, ∏ i : Fin (n - 1 + 1),
        F (prismIndex (n := n) (k := 1) (by omega) hn i)
          (prismPoint (n := n) (k := 1) (by omega) hn p.1 p.2 h i) =
      aux_rankOneRawIntegrand n hn c phi F p := by sorry
