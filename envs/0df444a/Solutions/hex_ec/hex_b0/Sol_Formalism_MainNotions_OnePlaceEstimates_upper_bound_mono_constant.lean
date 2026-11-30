-- Prove2me | solution 1 for Formalism.MainNotions.OnePlaceEstimates.upper_bound_mono_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:35:19.039377+00:00
-- url     : https://prove2.me/submissions/148716c1-0746-4344-85de-9c32fc57bb89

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
import Theorems.hex_40.hex_83.Thm_Formalism_MainNotions_one_le_b_of_StdHyp
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BpIneq_mono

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
namespace Formalism.MainNotions
namespace OnePlaceEstimates
theorem _root_.solution (D : D7) {Ch Cu Cg Cg' Cb Cb' : ℝ} (hCh : 0 < Ch) (hle : Cb ≤ Cb')
    (h : OnePlaceEstimates.UniformityTheoremBPrime D Ch Cu Cg Cg' Cb) : OnePlaceEstimates.UniformityTheoremBPrime D Ch Cu Cg Cg' Cb' :=
  fun L lam0 f μsec ka b hLoc hR hf hμ hN γ hG =>
    BpIneq_mono D L f μsec γ (one_le_b_of_StdHyp hCh hLoc.2.2.2.2.2.1) hle (h L lam0 f μsec ka b hLoc hR hf hμ hN γ hG)
end OnePlaceEstimates
end Formalism.MainNotions
