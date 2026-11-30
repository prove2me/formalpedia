-- Prove2me | Theorems.hex_39.hex_df.Thm_transitiveProj_mem_s
-- name    : transitiveProj_mem_s
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:52:04.195103+00:00
-- url     : https://prove2.me/theorems/39dfcf36-7718-5aec-a18f-fcd8b23b1c5b
-- title:
--   transitive Proj mem s: transitive Proj mem s
-- statement:
--   Transitive projection lands in s when u ∈ nets K.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L294-L302
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L294-L302

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem transitiveProj_mem_s {s : Set A} {D : ℝ} (dn : DyadicNets s D)
    (hnet_nonempty : ∀ k, (dn.nets k).Nonempty)
    (K k : ℕ) (u : A) (hu : u ∈ dn.nets K) :
    transitiveProj dn hnet_nonempty K k u ∈ s := by sorry
