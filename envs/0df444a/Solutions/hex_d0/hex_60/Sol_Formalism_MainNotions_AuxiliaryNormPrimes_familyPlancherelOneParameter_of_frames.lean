-- Prove2me | solution 1 for Formalism.MainNotions.AuxiliaryNormPrimes.familyPlancherelOneParameter_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:46:35.365291+00:00
-- url     : https://prove2.me/submissions/d8befebd-6ba2-43cb-b9ac-79a12d8d068b

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Theorems.hex_03.hex_67.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_plancherelBoundOneParameter_of_uniformity
import Theorems.hex_ec.hex_b0.Thm_Formalism_MainNotions_OnePlaceEstimates_upper_bound_mono_constant
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
open scoped ENNReal
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 C1 : ℝ)
namespace Formalism.MainNotions
namespace AuxiliaryNormPrimes
theorem _root_.solution (Ch Cβ Ca Cf Cb : ℝ) (hCh : 0 < Ch) (hβ : 1 ≤ Cβ) (hCa : 0 ≤ Ca) (hCf : 0 ≤ Cf)
    (h47 : ∀ Cn, ∃ Cs₀ Cs', ∀ Cs ≥ Cs₀, OnePlaceEstimates.FamilyUniformityTheoremBPrime Fm Ch Cn Cs Cs' Cb)
    (hAmp : ∀ Cn, Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i => AmpIsBessel (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Cn C1 Ca)
    (hFr : ∀ Cn, ∃ Cs₀, ∀ Cs ≥ Cs₀, ∀ x (i : Fm.Ix x), FrameChange (Fm.D x i) Ch Cs Cn Cf)
    (hStd : ∀ Cs Cs', Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i =>
      StdOfHyp (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Ch Cs Cs' Cβ)
    (hTF : Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i => TFrameOfHyp (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0) :
    AuxiliaryNormPrimes.FamilyPlancherelOneParameter Fm Cg cb Cu cT CT C0 C1 := by
  refine ⟨max (Ca + Cβ * (Cf + max Cb 0 + Cf * max Cb 0)) (max Cb 0), fun Cn => ?_⟩
  obtain ⟨a, Cs', h⟩ := h47 Cn
  obtain ⟨a', h'⟩ := hFr Cn
  exact Formalism.MainNotions.S.OwnEv.mono (fun C' Cl x i H =>
    AuxiliaryNormPrimes.plancherelBoundOneParameter_of_uniformity _ _ _ _ _ _ _ _ _ _ Cn C1 Ca Ch Cf (max a a') Cs' Cβ (max Cb 0) _ H.1.1 (h' _ (le_max_right _ _) x i) H.1.2 H.2
      (OnePlaceEstimates.upper_bound_mono_constant _ hCh (le_max_left _ _) (h _ (le_max_left _ _) x i)) hβ (le_max_right _ _)
      hCa hCf (le_max_left _ _) (le_max_right _ _)) (((hAmp Cn).and (hStd (max a a') Cs')).and hTF)
end AuxiliaryNormPrimes
end Formalism.MainNotions
