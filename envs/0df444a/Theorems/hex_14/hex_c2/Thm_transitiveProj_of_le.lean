-- Prove2me | Theorems.hex_14.hex_c2.Thm_transitiveProj_of_le
-- name    : transitiveProj_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:33.964927+00:00
-- url     : https://prove2.me/theorems/14c26371-4fa7-5e24-910c-3eba81235b96
-- title:
--   transitive Proj of le: transitive Proj of le
-- statement:
--   Transitive projection unfolds correctly when k ≥ K.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L262-L267
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L262-L267

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem transitiveProj_of_le {s : Set A} {D : ℝ} (dn : DyadicNets s D)
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (K k : ℕ) (hk : K ≤ k) (u : A) :
    transitiveProj dn hnet_nonempty K k u = u := by sorry
