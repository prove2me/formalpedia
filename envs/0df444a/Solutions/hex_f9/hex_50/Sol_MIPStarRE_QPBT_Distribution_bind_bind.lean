-- Prove2me | solution 1 for MIPStarRE.QPBT.Distribution.bind_bind
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T23:21:08.979683+00:00
-- url     : https://prove2.me/submissions/0ae6a0c5-77f4-40b1-b545-591bec52ba8a

-- Generated proof for MIPStarRE.QPBT.Distribution.bind_bind.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_42.hex_fd.Def_LIDT_MIPStarRE_LDT_Tactic_AvgCongr
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_6b.hex_c7.Def_QPBT_QPBT_Games_DistributionAux

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT

/-! # Operations on finite distributions

Finite distributions support products, convex mixtures, dependent binds,
normalized restrictions, and push-forwards.  Uniform laws are preserved by
bijections and balanced maps, their product projections are uniform, and
dependent uniform sampling agrees with push-forward from a product.
-/



open scoped BigOperators

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT

















/-! ### Push-forwards of finite and uniform distributions

The results of this section are not named in the paper.  They record the
elementary behaviour of push-forwards of finite distributions, and of uniform
distributions on finite types, that the line-point samplers of the low-degree
game and the identification of question distributions with typed conditionally
linear distributions rely on.
-/





















/-! ## Elementary rewriting of finite distributions -/







/-! ## Reindexing a dependent mixture -/







/-! ## Associativity of dependent mixtures -/

theorem solution {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (μ : _root_.LIDT.MIPStarRE.LDT.Distribution α) (ν : α → _root_.LIDT.MIPStarRE.LDT.Distribution β) (ρ : β → _root_.LIDT.MIPStarRE.LDT.Distribution γ) :
    _root_.MIPStarRE.QPBT.Distribution.bind (_root_.MIPStarRE.QPBT.Distribution.bind μ ν) ρ =
      _root_.MIPStarRE.QPBT.Distribution.bind μ (fun a => _root_.MIPStarRE.QPBT.Distribution.bind (ν a) ρ) := by
  classical
  refine _root_.MIPStarRE.QPBT.Distribution.ext_of_support_of_weight ?_ ?_
  · change (μ.support.biUnion (fun a => (ν a).support)).biUnion
        (fun b => (ρ b).support) =
      μ.support.biUnion (fun a => (ν a).support.biUnion (fun b => (ρ b).support))
    ext c
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨b, ⟨a, ha, hb⟩, hc⟩
      exact ⟨a, ha, b, hb, hc⟩
    · rintro ⟨a, ha, b, hb, hc⟩
      exact ⟨b, ⟨a, ha, hb⟩, hc⟩
  · funext c
    change (∑ b ∈ μ.support.biUnion (fun a => (ν a).support),
        (∑ a ∈ μ.support, μ.weight a * (ν a).weight b) * (ρ b).weight c) =
      ∑ a ∈ μ.support, μ.weight a *
        ∑ b ∈ (ν a).support, (ν a).weight b * (ρ b).weight c
    rw [Finset.sum_congr rfl fun b _ =>
      Finset.sum_mul μ.support (fun a => μ.weight a * (ν a).weight b)
        ((ρ b).weight c), Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hsub : (ν a).support ⊆ μ.support.biUnion (fun a => (ν a).support) :=
      fun b hb => Finset.mem_biUnion.mpr ⟨a, ha, hb⟩
    have hzero : ∀ b ∈ μ.support.biUnion (fun a => (ν a).support),
        b ∉ (ν a).support →
        μ.weight a * ((ν a).weight b * (ρ b).weight c) = 0 := by
      intro b _ hbnot
      rw [(ν a).outsideSupport b hbnot, zero_mul, mul_zero]
    rw [Finset.mul_sum, Finset.sum_subset hsub hzero]
    exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
