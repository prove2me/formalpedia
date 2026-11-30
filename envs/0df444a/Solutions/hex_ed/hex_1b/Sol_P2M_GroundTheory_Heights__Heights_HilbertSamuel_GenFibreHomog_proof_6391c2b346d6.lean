-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_proof_6391c2b346d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:05:52.835271+00:00
-- url     : https://prove2.me/submissions/652a8866-99a8-4c06-b5d0-c2ef70071c31

import Mathlib
import Definitions.hex_ed.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenFibreHomog
import Definitions.hex_16.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenFibreHomog
import Theorems.hex_75.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_isMultiHomogIdeal_mCoordIdeal_2193b22c2b86
import Theorems.hex_dc.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_isHomogeneous_of_isMultiHomogIdeal_622cee73e38d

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GenFibreHomog
attribute [local instance] MvPolynomial.weightedGradedAlgebra
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace GenFibreHomog
theorem _root_.solution : GenFibreHomog.Statement := by
  intro K _ _ ι _ Ω _ y
  have hI := isHomogeneous_of_isMultiHomogIdeal (isMultiHomogIdeal_mCoordIdeal y)
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists _ _).mp hI
  have hJ : ((mCoordIdeal y).map (MvPolynomial.map (Int.castRingHom ℚ))).IsHomogeneous
      (weightedHomogeneousSubmodule ℚ (NumbersDVR.blockWeight ι)) := by
    rw [hS, Ideal.map_span]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩
    obtain ⟨b, hb⟩ := s.2
    refine ⟨b, ?_⟩
    rw [mem_weightedHomogeneousSubmodule] at hb ⊢
    intro d hd
    apply hb
    intro h0
    apply hd
    rw [coeff_map, h0, map_zero]
  intro f hf b
  exact weightedHomogeneousComponent_mem_of_mem ℚ _ hJ hf b
end GenFibreHomog
end GroundTheory.Heights₂.Heights.HilbertSamuel
