-- Prove2me | Theorems.hex_04.hex_22.Thm_GlobalTheory_T_cocompact_lattice_unit_covolume
-- name    : GlobalTheory.T.cocompact_lattice_unit_covolume
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:44:39.724363+00:00
-- url     : https://prove2.me/theorems/0422cfd1-1ce1-586e-98fa-a235a819423f
-- title:
--   T: cocompact lattice unit covolume
-- statement:
--   The T construction uses the cocompact lattice unit covolume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocompactLatticeUnitCovolumeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocompactLatticeUnitCovolumeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactLatticeUnitCovolume
import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_ab.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactLatticeUnitCovolumeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cocompact_lattice_unit_covolume : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [Countable Γ] [DiscreteTopology Γ] (K : Set G), IsCompact K → (∀ g : G, ∃ γ : Γ, γ • g ∈ K) → ∃ (μ : Measure G) (𝓕 : Set G), μ.IsHaarMeasure ∧ IsFundamentalDomain Γ 𝓕 μ ∧ μ 𝓕 = 1 := by sorry
