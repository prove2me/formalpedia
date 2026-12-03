-- Prove2me | solution 1 for ExpanderBIS.HardCore.hcWeight_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:19:40.429968+00:00
-- url     : https://prove2.me/submissions/59aad78d-de5d-44c9-80ac-c4c1316a00e6

import Definitions.hex_7b.hex_c2.Def_ExpanderBIS_HardCore_Setting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 400000

open Finset ExpanderBIS.HardCore

private lemma polymer_small {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (side γ : Finset V) (hγ : γ ∈ sidePolymers G side) :
    γ ⊆ side ∧ 2 * #γ ≤ #side := by
  classical
  exact ⟨(Finset.mem_filter.mp hγ).2.1, (Finset.mem_filter.mp hγ).2.2.1⟩

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (O : Finset V) (α lam : ℝ)
    (hα : 0 < α) (hbip : IsBipartiteWrt G O) (hG : IsBipExpander G O α) (hlam : 0 < lam)
    (side : Finset V) (hside : side = O ∨ side = univ \ O)
    (γ : Finset V) (hγ : γ ∈ sidePolymers G side) :
    hcWeight G lam γ ≤ (1 + lam) ^ (-(α * (#γ : ℝ))) := by
  classical
  have hsmall := polymer_small G side γ hγ
  have hexp : (1 + α) * (#γ : ℝ) ≤ (#(vertexBoundary G γ) : ℝ) := by
    rcases hside with rfl | rfl
    · exact hG.1 γ hsmall.1 hsmall.2
    · exact hG.2 γ hsmall.1 hsmall.2
  have hbase : 0 < 1 + lam := by linarith
  have hbase_one : 1 ≤ 1 + lam := by linarith
  unfold hcWeight
  calc
    lam ^ #γ / (1 + lam) ^ #(vertexBoundary G γ)
        ≤ (1 + lam) ^ #γ / (1 + lam) ^ #(vertexBoundary G γ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hlam.le (by linarith) #γ)
        (pow_nonneg hbase.le _)
    _ = (1 + lam) ^ ((#γ : ℝ) - (#(vertexBoundary G γ) : ℝ)) := by
      simp only [Real.rpow_sub hbase, Real.rpow_natCast]
    _ ≤ (1 + lam) ^ (-(α * (#γ : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hbase_one (by linarith [hexp])
