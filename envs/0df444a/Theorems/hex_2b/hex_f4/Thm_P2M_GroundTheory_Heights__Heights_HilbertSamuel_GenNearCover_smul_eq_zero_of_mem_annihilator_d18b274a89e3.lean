-- Prove2me | Theorems.hex_2b.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_smul_eq_zero_of_mem_annihilator_d18b274a89e3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_smul_eq_zero_of_mem_annihilator_d18b274a89e3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:21:40.619479+00:00
-- url     : https://prove2.me/theorems/2bf4b95a-c848-5d7e-90c6-492e6fc93949
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover smul eq zero of mem annihilator d18b274a89e3: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover smul eq zero of mem an
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover smul eq zero of mem annihilator d18b274a89e3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover smul eq zero of mem annihilator d18b274a89e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearCover.lean#L126-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearCover.lean#L126-L130

import Mathlib
import Definitions.hex_06.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearCover
import Definitions.hex_6a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGradedSubmodules
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_03.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearCover
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {S : Type*} [CommRing S] {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*}
  [∀ k, Fintype (ι k)]
omit [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_smul_eq_zero_of_mem_annihilator_d18b274a89e3 {M : Type*} [AddCommGroup M] [Module (MRingOver S ι) M]
    {T : Submonoid (MRingOver S ι)} {v : MRingOver S ι} (hv : v ∈ Module.annihilator (MRingOver S ι) M)
    (y : LocalizedModule T M) : v • y = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenNearCover».«smul_eq_zero_of_mem_annihilator» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_smul_eq_zero_of_mem_annihilator_d18b274a89e3
