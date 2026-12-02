-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_smul_localLattice_mem_5c885e639ba5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:29:45.805254+00:00
-- url     : https://prove2.me/submissions/19e62afc-af41-4bf5-a1e0-171ba1433879

import Mathlib
import Definitions.hex_8c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Statements
import Definitions.hex_a0.hex_c8.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_AlgebraMapFMemLocIntegers
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_ad.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations
import Theorems.hex_0f.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_toLocal_smul__f62ff8089984
import Theorems.hex_f1.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_smul_mem_of_mem_span_33c87f8b13a3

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
namespace GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) {L L' : Submodule (𝓞 K) V} (D : 𝓞 K)
    (h : ∀ m ∈ L, D • m ∈ L') {y : v.adicCompletion K ⊗[K] V} (hy : y ∈ localLattice v L) :
    algebraMap K (v.adicCompletion K) (D : K) • y ∈ localLattice v L' := by
  refine smul_mem_of_mem_span v _ _ ?_ hy
  rintro _ ⟨m, hm, rfl⟩
  rw [← toLocal_smul']
  exact subset_span ⟨_, h m hm, rfl⟩
end GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
