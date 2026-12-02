-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_smul_mem_of_mem_span_33c87f8b13a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:28:26.795164+00:00
-- url     : https://prove2.me/submissions/6b7b62fe-b256-40ea-a3fb-ee26e0a594d4

import Mathlib
import Definitions.hex_8c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Statements
import Definitions.hex_a0.hex_c8.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_AlgebraMapFMemLocIntegers
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_ad.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LatticeLemmas
open NumberField TensorProduct IsDedekindDomain Submodule
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
set_option linter.unusedSectionVars false
variable (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
theorem _root_.solution
    (P : Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V))
    (k : v.adicCompletion K) {s : Set (v.adicCompletion K ⊗[K] V)} (hs : ∀ y ∈ s, k • y ∈ P)
    {y : v.adicCompletion K ⊗[K] V} (hy : y ∈ span (v.adicCompletionIntegers K) s) : k • y ∈ P := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => rw [smul_zero]; exact zero_mem _
  | add x z _ _ hx hz => rw [smul_add]; exact add_mem hx hz
  | smul o x _ hx =>
    rw [← algebraMap_smul (v.adicCompletion K) o x, smul_smul, mul_comm, ← smul_smul,
      algebraMap_smul]
    exact P.smul_mem o hx
end GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
