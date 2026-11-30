-- Prove2me | solution 1 for FeinbergLiang.ACOE.arzela_ascoli_seq_real
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:17:03.819828+00:00
-- url     : https://prove2.me/submissions/2cc7c6f2-708c-4f52-b445-2d427e627cf5

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FLA_AA

theorem pointwise_subseq (f : ℕ → ℝ → ℝ) (hf : Equicontinuous f)
    (hb : ∀ x, BddAbove (Set.range fun n => |f n x|)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : ℝ → ℝ, ∀ x, Tendsto (fun k => f (ψ k) x) atTop (𝓝 (g x)) := by
  obtain ⟨u, hu⟩ := exists_dense_seq ℝ
  have hM : ∀ j, ∃ M, ∀ n, |f n (u j)| ≤ M := fun j => by
    obtain ⟨M, hM⟩ := hb (u j)
    exact ⟨M, fun n => hM ⟨n, rfl⟩⟩
  choose M hM using hM
  set s : Set (ℕ → ℝ) := Set.pi Set.univ (fun j => Set.Icc (-M j) (M j))
  have hs : IsCompact s := isCompact_univ_pi (fun j => isCompact_Icc)
  have hx : ∀ n, (fun j => f n (u j)) ∈ s := fun n j _ => abs_le.mp (hM j n)
  obtain ⟨a, -, ψ, hψ, hlim⟩ := hs.tendsto_subseq hx
  have hlimj : ∀ j, Tendsto (fun k => f (ψ k) (u j)) atTop (𝓝 (a j)) := fun j =>
    (continuous_apply j).continuousAt.tendsto.comp hlim
  -- Cauchy at every x
  have hC : ∀ x, CauchySeq (fun k => f (ψ k) x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have he := hf x
    rw [Metric.equicontinuousAt_iff] at he
    obtain ⟨δ, hδ, hδx⟩ := he (ε / 3) (by positivity)
    obtain ⟨j, hj⟩ : ∃ j, dist x (u j) < δ := by
      have := hu.exists_dist_lt x hδ
      obtain ⟨j, hj⟩ := this
      exact ⟨j, hj⟩
    have hcj := (hlimj j).cauchySeq
    rw [Metric.cauchySeq_iff] at hcj
    obtain ⟨N, hN⟩ := hcj (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hδx (u j) (by rw [dist_comm]; exact hj) (ψ m)
    have h2 := hδx (u j) (by rw [dist_comm]; exact hj) (ψ n)
    have h3 := hN m hm n hn
    calc dist (f (ψ m) x) (f (ψ n) x)
        ≤ dist (f (ψ m) x) (f (ψ m) (u j)) + dist (f (ψ m) (u j)) (f (ψ n) (u j))
          + dist (f (ψ n) (u j)) (f (ψ n) x) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [dist_comm (f (ψ n) (u j))]; gcongr
      _ = ε := by ring
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hC x)
  exact ⟨ψ, hψ, g, hg⟩

end FLA_AA

open FLA_AA in
theorem solution (f : ℕ → ℝ → ℝ) (hf : Equicontinuous f)
    (hb : ∀ x, BddAbove (Set.range fun n => |f n x|)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : ℝ → ℝ, Continuous g ∧
      ∀ C : Set ℝ, IsCompact C → TendstoUniformlyOn (fun k => f (ψ k)) g atTop C := by
  obtain ⟨ψ, hψ, g, hg⟩ := pointwise_subseq f hf hb
  have hF : Equicontinuous (fun k => f (ψ k)) := fun x => (hf x).comp ψ
  have hpt : Tendsto (fun k => f (ψ k)) atTop (𝓝 g) := tendsto_pi_nhds.mpr hg
  refine ⟨ψ, hψ, g, hpt.continuous_of_equicontinuous hF, ?_⟩
  intro C hC
  set 𝔖 : Set (Set ℝ) := {K | IsCompact K}
  have hcov : ⋃₀ 𝔖 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact ⟨{x}, isCompact_singleton, rfl⟩
  have key := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi (F := fun k => f (ψ k))
    (𝔖 := 𝔖) (fun K hK => hK) hcov (fun K _ => hF.equicontinuousOn K) atTop g).mpr hpt
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn] at key
  exact key C hC
