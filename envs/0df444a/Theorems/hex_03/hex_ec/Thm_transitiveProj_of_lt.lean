-- Prove2me | Theorems.hex_03.hex_ec.Thm_transitiveProj_of_lt
-- name    : transitiveProj_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:40.687741+00:00
-- url     : https://prove2.me/theorems/03ec8de8-2243-5277-9609-90eb9c1bd882
-- title:
--   transitive Proj of lt: transitive Proj of lt
-- statement:
--   Transitive projection unfolds correctly when k < K.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L270-L276
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L270-L276

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem transitiveProj_of_lt {s : Set A} {D : ℝ} (dn : DyadicNets s D)
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (K k : ℕ) (hk : k < K) (u : A) :
    transitiveProj dn hnet_nonempty K k u =
      projectToNet dn k (hnet_nonempty k) (transitiveProj dn hnet_nonempty K (k + 1) u) := by sorry
