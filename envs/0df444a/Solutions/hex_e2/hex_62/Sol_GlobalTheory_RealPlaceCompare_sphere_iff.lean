-- Prove2me | solution 1 for GlobalTheory.RealPlaceCompare.sphere_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:06.168296+00:00
-- url     : https://prove2.me/submissions/ec349228-46f3-4d6b-b19a-1e96e458e81a

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExpStatement
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPointStatement
import Definitions.hex_1b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadricStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmFormStatement
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Theorems.hex_95.hex_47.Thm_GlobalTheory_RealPlaceCompare_qf_eq
import Theorems.hex_40.hex_61.Thm_GlobalTheory_RealPlaceCompare_cM_eq
import Theorems.hex_40.hex_09.Thm_GlobalTheory_RealPlaceCompare_exists_isDxDq
import Theorems.hex_4b.hex_e8.Thm_GlobalTheory_RealPlaceCompare_isDxDq_local
import Theorems.hex_54.hex_14.Thm_GlobalTheory_RealPlaceCompare_fib_eq
import Theorems.hex_5a.hex_8e.Thm_GlobalTheory_RealPlaceCompare_ae_qf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealPlaceCompare
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.RealPlaceCompare
theorem _root_.solution : PerpendicularEmbedding.SphereMass ↔ ActionCoordinates.SphereVolume := by
  constructor
  · intro h M hM fib' hfib'
    obtain ⟨⟨fib, hfib⟩, h2⟩ := h M hM
    rw [fib_eq one_ne_zero hfib hfib', cM_eq, ← h2 fib hfib, qf_eq]
    exact measure_congr (Filter.eventuallyEq_univ.2 (ae_qf hfib 1))
  · intro h M hM
    refine ⟨exists_isDxDq M 0, fun fib hfib => ?_⟩
    rw [← cM_eq, ← h M hM fib (isDxDq_local hfib 1), qf_eq]
    exact (measure_congr (Filter.eventuallyEq_univ.2 (ae_qf hfib 1))).symm
end GlobalTheory.RealPlaceCompare
