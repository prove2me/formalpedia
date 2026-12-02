-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.continuousAt_weighted_cfc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:51:40.165101+00:00
-- url     : https://prove2.me/submissions/c7bac0d0-8ec8-4daa-ac4b-f9e60487378b

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_c0.hex_de.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportContinuity
import Theorems.hex_2a.hex_f8.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_continuous_weightedScalar
import Theorems.hex_a1.hex_57.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_tendstoUniformlyOn_weightedScalar


set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {A : ℝ × ℝ → B H}
    (hA : ContinuousAt A (1, 1)) (hAnn : ∀ p, 0 ≤ A p) :
    ContinuousAt (fun p : ℝ × ℝ => cfc (weightedScalar p.2) (A p)) (1, 1) := by
  let S := Metric.closedBall (0 : ℝ) (‖A (1, 1)‖ + 1)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hnorm : ∀ᶠ p in 𝓝 ((1 : ℝ), (1 : ℝ)), ‖A p‖ < ‖A (1, 1)‖ + 1 :=
    hA.norm.eventually (eventually_lt_nhds (lt_add_one _))
  have hspec : ∀ᶠ p in 𝓝 ((1 : ℝ), (1 : ℝ)), spectrum ℝ (A p) ⊆ S := by
    filter_upwards [hnorm] with p hp
    exact (spectrum.subset_closedBall_norm (A p)).trans (Metric.closedBall_subset_closedBall hp.le)
  have hfun : Filter.Tendsto
      (fun s : ℝ => UniformOnFun.ofFun {S} (weightedScalar s)) (𝓝 1)
      (𝓝 (UniformOnFun.ofFun {S} (weightedScalar 1))) := by
    rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
    intro T hT
    obtain rfl := Set.mem_singleton_iff.mp hT
    exact tendstoUniformlyOn_weightedScalar hS
  have hfuns : Filter.Tendsto
      (fun p : ℝ × ℝ => UniformOnFun.ofFun {S} (weightedScalar p.2)) (𝓝 (1, 1))
      (𝓝 (UniformOnFun.ofFun {S} (weightedScalar 1))) :=
    hfun.comp (continuous_snd.tendsto ((1 : ℝ), (1 : ℝ)))
  have hpair := hfuns.prodMk hA
  rw [← nhds_prod_eq] at hpair
  have hmem : ∀ᶠ p in 𝓝 ((1 : ℝ), (1 : ℝ)),
      (UniformOnFun.ofFun {S} (weightedScalar p.2), A p) ∈
        {f | ContinuousOn (UniformOnFun.toFun {S} f) S} ×ˢ
          {a : B H | IsSelfAdjoint a ∧ spectrum ℝ a ⊆ S} := by
    filter_upwards [hspec,
      (continuousAt_snd : ContinuousAt Prod.snd ((1 : ℝ), (1 : ℝ))).eventually
        (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num))] with p hp hs
    exact ⟨(continuous_weightedScalar hs).continuousOn, IsSelfAdjoint.of_nonneg (hAnn p), hp⟩
  exact (continuousOn_cfc_setProd (A := B H) hS).continuousWithinAt
    hmem.self_of_nhds |>.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hpair, hmem⟩)
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
