-- Prove2me | solution 1 for LeanPool.CencovPetz.MonotoneMetricFamily.eq_of_replicate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T17:26:55.27708+00:00
-- url     : https://prove2.me/submissions/efcbf045-08c8-4af1-8fb8-07eb1210a72b

module
public import Definitions.hex_b7.hex_13.Def_LeanPool_CencovPetz_Replication
public import Definitions.hex_fe.hex_86.Def_LeanPool_CencovPetz_MonotoneMetric
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Definitions.hex_58.hex_a3.Def_LeanPool_CencovPetz_LeftInverseIsometry
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Definitions.hex_1f.hex_4a.Def_LeanPool_CencovPetz_ReplicationInvariance
public import Theorems.hex_de.hex_f5.Thm_LeanPool_CencovPetz_MarkovMorphism_coarsen_pushforward_replicate
public import Theorems.hex_4c.hex_f1.Thm_LeanPool_CencovPetz_MarkovMorphism_coarsen_tangentPushforward_replicate
public import Theorems.hex_11.hex_1b.Thm_LeanPool_CencovPetz_MarkovMorphism_tangentPushforwardLinear_apply
public import Theorems.hex_36.hex_b0.Thm_LeanPool_CencovPetz_MonotoneMetricFamily_eq_of_left_inverse
public import Theorems.hex_c8.hex_aa.Thm_LeanPool_CencovPetz_Simplex_uniform_apply
public import Theorems.hex_bf.hex_7d.Thm_LeanPool_CencovPetz_fisherBilin_apply
attribute [local simp] LeanPool.CencovPetz.MarkovMorphism.tangentPushforwardLinear_apply
attribute [local simp] LeanPool.CencovPetz.Simplex.uniform_apply
attribute [local simp] LeanPool.CencovPetz.fisherBilin.apply



set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.CencovPetz
open scoped BigOperators
universe u
variable {α : Type u} [Fintype α]
open LeanPool.CencovPetz.MonotoneMetricFamily
namespace LeanPool.CencovPetz.MonotoneMetricFamily
theorem _root_.solution (G : MonotoneMetricFamily) (m : ℕ) (hm : 0 < m) (p : Simplex α)
    (u v : tangentSpace (α := α)) :
    G.g (α := α × Fin m) ((MarkovMorphism.replicate (α := α) m hm).pushforward p)
        ((MarkovMorphism.replicate (α := α) m hm).tangentPushforward u)
        ((MarkovMorphism.replicate (α := α) m hm).tangentPushforward v)
      = G.g (α := α) p u v := by
  classical
  let κ : MarkovMorphism α (α × Fin m) := MarkovMorphism.replicate (α := α) m hm
  let κ' : MarkovMorphism (α × Fin m) α := MarkovMorphism.coarsen (α := α) m hm
  refine MonotoneMetricFamily.eq_of_left_inverse
    (G := G) (κ := κ) (κ' := κ') (p := p) ?_ ?_ u v
  · simpa [κ, κ'] using
      MarkovMorphism.coarsen_pushforward_replicate
        (α := α) (m := m) (hm := hm) (p := p)
  · intro u
    simpa [κ, κ'] using
      MarkovMorphism.coarsen_tangentPushforward_replicate
        (α := α) (m := m) (hm := hm) (u := u)
end LeanPool.CencovPetz.MonotoneMetricFamily
