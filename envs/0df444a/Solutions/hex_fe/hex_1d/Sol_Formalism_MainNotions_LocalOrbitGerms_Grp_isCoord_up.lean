-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Grp.isCoord_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:40:58.76618+00:00
-- url     : https://prove2.me/submissions/bda5906e-671b-4094-ac3b-74ad578cbbf8

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Theorems.hex_21.hex_52.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_mk_diag
import Theorems.hex_61.hex_75.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_mk_neg
import Theorems.hex_f5.hex_f4.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_isUpUni_mk
import Theorems.hex_ee.hex_7d.Thm_Formalism_DoubleCosetMeasures_P_Phase_up_zero
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Grp
variable {K : Type} [CommRing K] {n : ℕ}
namespace Formalism.MainNotions.LocalOrbitGerms.Grp
theorem _root_.solution (n : ℕ) : IsCoord (K := K) (PU n) (upUniG K n) where
  ne p hp := ne_of_lt hp
  det x := isUpUni_det K (isUpUni_mk (fun _ hp => hp) x)
  mem g := by
    constructor
    · intro hg
      have hg' : IsUpUni (g : Matrix (Fin n) (Fin n) K) := hg
      refine ⟨fun p => (g : Matrix (Fin n) (Fin n) K) p.1.1 p.1.2, ?_⟩
      ext a b
      by_cases hab : a = b
      · subst hab; rw [mk_diag, hg'.2]
      · by_cases hp : PU n (a, b)
        · rw [mk_pos _ _ hab hp]
        · rw [mk_neg _ _ hab hp]
          exact Formalism.DoubleCosetMeasures.P.Phase.up_zero hg' (lt_of_le_of_ne (not_lt.1 hp) (Ne.symm hab))
    · rintro ⟨x, hx⟩
      show IsUpUni (g : Matrix (Fin n) (Fin n) K)
      rw [hx]
      exact isUpUni_mk (fun _ hp => hp) x
end Formalism.MainNotions.LocalOrbitGerms.Grp
