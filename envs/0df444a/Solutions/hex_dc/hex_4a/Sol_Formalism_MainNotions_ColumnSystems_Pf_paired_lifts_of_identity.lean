-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.paired_lifts_of_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T05:40:18.218933+00:00
-- url     : https://prove2.me/submissions/37e82d5f-7e4c-4f3b-8b86-d238fd79262e

import Definitions.hex_5d.hex_19.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Beyond44OfRestRawTail
import Definitions.hex_d0.hex_b9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TestFlat
import Definitions.hex_ad.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SegFormZeroRight
import Definitions.hex_e7.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PairedLiftAtOfIdentity
import Theorems.hex_03.hex_79.Thm_Formalism_MainNotions_ColumnSystems_Pf_testFlatAt1
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_ColumnSystems_Pf_srcHalf1_of
import Theorems.hex_39.hex_58.Thm_Formalism_MainNotions_ColumnSystems_Pf_paired_lift_at_of_identity
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_72.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_mono
import Theorems.hex_25.hex_93.Thm_Formalism_MainNotions_ColumnSystems_Pf_lemma44_identity_of_raw_tail
import Theorems.hex_c6.hex_0a.Thm_Formalism_MainNotions_ColumnSystems_Pf_monoAt
import Theorems.hex_3d.hex_aa.Thm_Formalism_MainNotions_ColumnSystems_Pf_planeAt
import Theorems.hex_b3.hex_58.Thm_Formalism_MainNotions_ColumnSystems_Pf_restKeptBL
import Theorems.hex_11.hex_ab.Thm_Formalism_MainNotions_ColumnSystems_Pf_symIntAt
import Theorems.hex_f9.hex_fa.Thm_Formalism_MainNotions_ColumnSystems_Pf_thr_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hW : WittIdent) (hRT : RestRawTail1) (hForm : RestForm) : RestPairLift := by
  have hAll := TransportedAlt.and (TransportedAlt.and (TransportedAlt.and hRT restKeptBL) hForm) thr_std
  refine TransportedAlt.mono ?_ hAll
  rintro C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc ⟨⟨⟨hR, hK⟩, hF⟩, -, hstd⟩
  refine ⟨30, by norm_num, fun Ct hCt => ?_⟩
  exact paired_lift_at_of_identity hW testFlatAt1
    (srcHalf1_of (le_refl 13) hCt hstd (lemma44_identity_of_raw_tail hR hK) monoAt planeAt (symIntAt C0 CE1 CE2)) hF
end Formalism.MainNotions.ColumnSystems.Pf
