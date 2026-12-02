-- Prove2me | Theorems.hex_43.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_mem_localLattice_latticeOfLocal_7c2d86619db5
-- name    : P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_mem_localLattice_latticeOfLocal_7c2d86619db5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T15:26:21.296547+00:00
-- url     : https://prove2.me/theorems/432d24ce-6ed1-53ad-82e0-77d4fff2cc19
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations mem local Lattice lattice Of Local 7c2d86619db5: P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations mem local Lattice lattice Of Local 7c2d86619db5 construction uses the P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations mem local Lattice lattice Of Local 7c2d86619db5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L238-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L238-L337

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

theorem P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_mem_localLattice_latticeOfLocal_7c2d86619db5 (M₁ : FullLattice K V)
    (N : ∀ v : HeightOneSpectrum (𝓞 K),
      Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V))
    (hfin : {v | N v ≠ localLattice v M₁.carrier}.Finite) {D : 𝓞 K} (hD : D ≠ 0)
    (hDN : ∀ v : HeightOneSpectrum (𝓞 K),
      ∀ y ∈ N v, algebraMap K (v.adicCompletion K) (D : K) • y ∈ localLattice v M₁.carrier)
    (hDM : ∀ v : HeightOneSpectrum (𝓞 K),
      ∀ y ∈ localLattice v M₁.carrier, algebraMap K (v.adicCompletion K) (D : K) • y ∈ N v)
    (v : HeightOneSpectrum (𝓞 K)) {y : v.adicCompletion K ⊗[K] V} (hy : y ∈ N v) :
    y ∈ localLattice v (latticeOfLocal N) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeLemmas».«LatticeOfLocalisations».«mem_localLattice_latticeOfLocal» := P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_mem_localLattice_latticeOfLocal_7c2d86619db5
