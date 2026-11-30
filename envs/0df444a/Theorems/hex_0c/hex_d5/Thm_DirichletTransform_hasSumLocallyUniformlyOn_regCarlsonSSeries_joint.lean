-- Prove2me | Theorems.hex_0c.hex_d5.Thm_DirichletTransform_hasSumLocallyUniformlyOn_regCarlsonSSeries_joint
-- name    : DirichletTransform.hasSumLocallyUniformlyOn_regCarlsonSSeries_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:44.164999+00:00
-- url     : https://prove2.me/theorems/0cd51cb4-f92c-47d6-97b2-e06ff592fa9d
-- title:
--   Dirichlet Transform: has Sum Locally Uniformly On reg Carlson SSeries joint
-- statement:
--   The exponential series converges locally uniformly jointly in parameters and nodes.
--   The coordinates `Sum.inl i` represent parameters and `Sum.inr i` represent nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L29-L48
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L29-L48

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_18.hex_1e.Def_Carlson_S_Analytic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasSumLocallyUniformlyOn_regCarlsonSSeries_joint :
    HasSumLocallyUniformlyOn
      (fun (n : ℕ) (q : Sum ι ι → ℂ) =>
        (Nat.factorial n : ℂ)⁻¹ * regCarlsonR n (fun i => q (.inr i)) (fun i => q (.inl i)))
      (fun q => regCarlsonSSeries (fun i => q (.inr i)) (fun i => q (.inl i))) Set.univ := by sorry
