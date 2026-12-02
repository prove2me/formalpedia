-- Prove2me | Theorems.hex_42.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_latticeOfLocal_spec_817c664d9ca7
-- name    : P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_latticeOfLocal_spec_817c664d9ca7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:27:11.672464+00:00
-- url     : https://prove2.me/theorems/42c7cf5e-719c-50ee-80e5-e3329cf598f7
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations lattice Of Local spec 817c664d9ca7: P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations lattice Of L
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations lattice Of Local spec 817c664d9ca7 construction uses the P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations lattice Of Local spec 817c664d9ca7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L339-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L339-L390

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

theorem P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_latticeOfLocal_spec_817c664d9ca7 (M₁ : FullLattice K V)
    (N : ∀ v : HeightOneSpectrum (𝓞 K),
      Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V))
    (hN : ∀ v, IsLocalLattice v (N v)) (hfin : {v | N v ≠ localLattice v M₁.carrier}.Finite) :
    (latticeOfLocal N).FG ∧ span K (latticeOfLocal N : Set V) = ⊤ ∧
      ∀ v, localLattice v (latticeOfLocal N) = N v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeLemmas».«LatticeOfLocalisations».«latticeOfLocal_spec» := P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_latticeOfLocal_spec_817c664d9ca7
