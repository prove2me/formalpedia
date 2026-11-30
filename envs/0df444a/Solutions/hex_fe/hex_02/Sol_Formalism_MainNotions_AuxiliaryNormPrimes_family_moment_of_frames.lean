-- Prove2me | solution 1 for Formalism.MainNotions.AuxiliaryNormPrimes.family_moment_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:46:40.691664+00:00
-- url     : https://prove2.me/submissions/8b5dec7d-b5a9-4e15-9d9c-5cc8c219deda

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
import Theorems.hex_df.hex_03.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_moment_bound_of_frames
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
theorem _root_.solution (Ch Cβ Cs Cq0 Cr C2 : ℝ) (hCh : 0 ≤ Ch) (hβ : 1 ≤ Cβ) (h93 : OnePlaceEstimates.FamilySubmultiplicativeNorm Fm Ch Cs Cq0 Cr C2)
    (hMom : ∀ Cg cb Cu cT CT C0 : ℝ, ∀ Cn, Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i =>
      MomNormR (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Cn) (hS : ∀ x (i : Fm.Ix x), MuSHaar (Fm.D x i))
    (hStd : ∀ Cs Cs', Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i =>
      StdOfHyp (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Ch Cs Cs' Cβ)
    (hTF : Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i => TFrameOfHyp (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0)
    (hRg : ∀ Cn Cq, Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i =>
      RangeOfHyp (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Cs Cn Cq Cq0 Cr) :
    AuxiliaryNormPrimes.FamilyArchimedeanMomentBound Fm Cg cb Cu cT CT C0 C1 := by
  intro Cq
  refine ⟨Cβ * (C2 + Ch + 1), fun Cn => ?_⟩
  exact Formalism.MainNotions.S.OwnEv.mono (fun C' Cl x i H =>
    AuxiliaryNormPrimes.moment_bound_of_frames _ _ _ _ _ _ _ _ _ _ Cn C1 Cq Ch Cs 0 Cβ Cq0 Cr C2 _ H.2 (hS x i) H.1.1.1 H.1.1.2 H.1.2 (h93 x i) hβ hCh le_rfl)
    ((((hStd Cs 0).and hTF).and (hRg Cn Cq)).and (hMom Cg cb Cu cT CT C0 Cn))
end AuxiliaryNormPrimes
end Formalism.MainNotions
