-- Prove2me | Theorems.hex_45.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_localLattice_le_intCoords_19b49fa1eabd
-- name    : P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_localLattice_le_intCoords_19b49fa1eabd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:27:23.781301+00:00
-- url     : https://prove2.me/theorems/459bbb3d-271b-56f8-86bb-b439bda6b2ca
-- title:
--   P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations local Lattice le int Coords 19b49fa1eabd: P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations local
-- statement:
--   The P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations local Lattice le int Coords 19b49fa1eabd construction uses the P2 M Ground Theory Heights  Heights Lattice Lemmas Lattice Of Localisations local Lattice le int Coords 19b49fa1eabd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L155-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean#L155-L162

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

theorem P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_localLattice_le_intCoords_19b49fa1eabd {ι : Type*} (e : Module.Basis ι K V) :
    localLattice v (span (𝓞 K) (Set.range e)) ≤ intCoords v e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LatticeLemmas».«LatticeOfLocalisations».«localLattice_le_intCoords» := P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_localLattice_le_intCoords_19b49fa1eabd
