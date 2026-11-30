-- Prove2me | Theorems.hex_2b.hex_3f.Thm_OddOrder_Peterfalvi_S16_exists_etaGrid_intProjection_of_inner_self_eq
-- name    : OddOrder.Peterfalvi.S16.exists_etaGrid_intProjection_of_inner_self_eq
-- status  : Proved
-- author  : @burkh4rt
-- created : 2026-11-12T17:07:45.128203+00:00
-- url     : https://prove2.me/theorems/2b3f95e4-3c22-4c17-a229-837913f4329d
-- title:
--   Peterfalvi (11.9)(a): integral $\eta$-grid projection of a virtual character of norm $p+1$, with $\sum m_{ij}^2\le p+1$
-- statement:
--   Let $G$ be a finite group (with `Fintype G` and $|G|$ invertible in $\mathbb{C}$) and `base : S15.Hypothesis` a Peterfalvi §13 configuration with primes $p,q$ and orthonormal $\eta$-grid. Let $b\in\mathrm{ZIrr}(G)$ with $\langle b,b\rangle=p+1$. Then there are integers $m_{ij}$ ($i<q$, $j<p$) such that
--
--   - $\langle b,\eta_{ij}\rangle=m_{ij}$ for all $i,j$;
--   - $\langle b,b\rangle=\sum_{i,j}m_{ij}^2+\langle b-X,\ b-X\rangle$, where $X=\sum m_{ij}\eta_{ij}$ (`etaGridProjection base m`);
--   - $\sum_{i<q}\sum_{j<p} m_{ij}^2\le p+1$.
--
--   The coefficients are integers because $b$ is a virtual character and the $\eta_{ij}$ are characters or negatives thereof; the Pythagorean identity then bounds the sum of squares. In the $T$-side bridge, $b=\tau_T(\nu_0-\zeta)$.
-- source:
--   Yawara Ishida, Lean 4 formalization of the Feit–Thompson (odd order) theorem, github.com/yawara/odd-order @ 20a6fccbb63c (Apache-2.0), https://github.com/yawara/odd-order/blob/20a6fccbb63c0b138acda9f7fafd798c42f9441b/OddOrder/Peterfalvi/S16_NonExistenceG/TGapProjection.lean#L25-L77

import Definitions.hex_d0.hex_71.Def_OddOrder_Peterfalvi_S16_NonExistenceG_TSideTypeP
import Definitions.hex_e3.hex_e9.Def_OddOrder_Peterfalvi_S15_SAndT_Setup_HypothesisBasics
import Definitions.hex_e3.hex_d4.Def_OddOrder_Peterfalvi_S15_SAndT_Setup_HypothesisSwap
import Definitions.hex_1c.hex_30.Def_OddOrder_Peterfalvi_S15_SAndT_Setup_DegreesFirstSplit
import Definitions.hex_5f.hex_68.Def_OddOrder_Peterfalvi_S15_SAndT_Setup_PairStructure
import Definitions.hex_50.hex_44.Def_OddOrder_Peterfalvi_S15_SAndT_Setup_CountingLayer
import Definitions.hex_c5.hex_46.Def_OddOrder_Peterfalvi_S15_SAndT_Setup_Canonicalization
import Definitions.hex_be.hex_0b.Def_OddOrder_Peterfalvi_S13_ElementaryAbelianKernel
import Definitions.hex_3f.hex_cb.Def_OddOrder_BG_Ch2_Uniqueness_S07_Theorem74
import Definitions.hex_99.hex_71.Def_OddOrder_Peterfalvi_S15_SAndT_Setup_TSideDegrees
import Definitions.hex_70.hex_39.Def_OddOrder_Peterfalvi_S12_MaximalIII_IV_V_Core_Hypothesis
import Definitions.hex_ef.hex_c0.Def_OddOrder_Peterfalvi_S12_MaximalIII_IV_V_Core_CharacterParameters
import Definitions.hex_0d.hex_61.Def_OddOrder_Peterfalvi_S12_MaximalIII_IV_V_Core_DadeCalculations
import Definitions.hex_8a.hex_2f.Def_OddOrder_GroupTheory_RepresentationTheory_PrimeTIResidue
import Definitions.hex_2e.hex_f7.Def_OddOrder_GroupTheory_RepresentationTheory_InducedIrreducible
import Definitions.hex_f2.hex_d7.Def_OddOrder_GroupTheory_RepresentationTheory_ColumnOrthogonality
import Definitions.hex_32.hex_4a.Def_OddOrder_Peterfalvi_S13_Orthogonality
import Definitions.hex_2e.hex_7a.Def_OddOrder_Peterfalvi_S16_GridExpansion
import Definitions.hex_23.hex_65.Def_OddOrder_Peterfalvi_S15_CharacterDegreeEnginesSSide
import Definitions.hex_60.hex_7e.Def_OddOrder_Peterfalvi_S15_CharacterDegreeEngines
import Definitions.hex_68.hex_fe.Def_OddOrder_Peterfalvi_S15_CharacterDegreeSupply
import Definitions.hex_d4.hex_1f.Def_OddOrder_Peterfalvi_S16_NonExistenceG_CoherentProjectionRigidity

namespace OddOrder.Peterfalvi.S16

open OddOrder.RepresentationTheory

open scoped BigOperators

variable {G : Type*} [Group G]

open scoped Classical OddOrder.Peterfalvi.S12.FiniteInduce in

theorem exists_etaGrid_intProjection_of_inner_self_eq [Finite G]
    (base : OddOrder.Peterfalvi.S15.Hypothesis (G := G))
    [fintypeG : Fintype G]
    [invertibleG : Invertible (Nat.card G : ℂ)]
    {b : ClassFunction G ℂ} (hbZ : b ∈ ZIrr G)
    (hbnorm : ClassFunction.inner b b = (((base.p : ℤ) + 1) : ℂ)) :
    ∃ m : Fin base.q → Fin base.p → ℤ,
      (∀ i j, ClassFunction.inner b (base.eta i j) = (m i j : ℂ)) ∧
      ClassFunction.inner b b =
        ((∑ i : Fin base.q, ∑ j : Fin base.p, (m i j) ^ 2 : ℤ) : ℂ) +
          ClassFunction.inner (b - etaGridProjection base m)
            (b - etaGridProjection base m) ∧
      (∑ i : Fin base.q, ∑ j : Fin base.p, (m i j) ^ 2 : ℤ) ≤
        (base.p : ℤ) + 1 := by sorry

end OddOrder.Peterfalvi.S16
