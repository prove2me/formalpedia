-- Prove2me | Theorems.hex_20.hex_c2.Thm_Nikodym_LowerBound_ker_factor_inf_map_eq_map_mulLeft
-- name    : Nikodym.LowerBound.ker_factor_inf_map_eq_map_mulLeft
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:46.081462+00:00
-- url     : https://prove2.me/theorems/20c22cfc-b8c9-533e-9635-922c19a6868e
-- title:
--   Lower Bound: ker factor inf map eq map mul Left
-- statement:
--   Blueprint B01, kernel computation: for a homogeneous ideal `Q`, a form `G` of degree `e ≤ t`,
--   the part of the image `V_t` of `P_t` in `P ⧸ Q` killed by the factor map `P ⧸ Q → P ⧸ (Q ⊔ (G))`
--   is `ḡ • V_{t-e}`, the image of `V_{t-e}` under multiplication by the class of `G`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HypersurfaceDegree.lean#L41-L74
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HypersurfaceDegree.lean#L41-L74

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}

theorem Nikodym.LowerBound.ker_factor_inf_map_eq_map_mulLeft {Q : Ideal (MvPolynomial σ K)}
    (hQ : Q.IsHomogeneous (homogeneousSubmodule σ K)) {G : MvPolynomial σ K} {e : ℕ}
    (hG : G.IsHomogeneous e) {t : ℕ} (ht : e ≤ t) :
    LinearMap.ker (Ideal.Quotient.factorₐ K (le_sup_left : Q ≤ Q ⊔ Ideal.span {G})).toLinearMap ⊓
        (homogeneousSubmodule σ K t).map (Ideal.Quotient.mkₐ K Q).toLinearMap =
      ((homogeneousSubmodule σ K (t - e)).map (Ideal.Quotient.mkₐ K Q).toLinearMap).map
        (LinearMap.mulLeft K (Ideal.Quotient.mk Q G)) := by sorry
