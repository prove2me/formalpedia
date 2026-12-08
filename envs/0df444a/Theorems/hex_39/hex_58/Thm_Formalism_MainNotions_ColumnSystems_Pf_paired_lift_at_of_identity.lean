-- Prove2me | Theorems.hex_39.hex_58.Thm_Formalism_MainNotions_ColumnSystems_Pf_paired_lift_at_of_identity
-- name    : Formalism.MainNotions.ColumnSystems.Pf.paired_lift_at_of_identity
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:56:22.3944+00:00
-- url     : https://prove2.me/theorems/3958687b-9f4d-5162-897c-b4c28212d949
-- title:
--   Pf: paired lift at of identity
-- statement:
--   The Pf construction uses the paired lift at of identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/PairedLiftAtOfIdentity.lean#L163-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/PairedLiftAtOfIdentity.lean#L163-L234

import Definitions.hex_5d.hex_19.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Beyond44OfRestRawTail
import Definitions.hex_d0.hex_b9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TestFlat
import Definitions.hex_ad.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SegFormZeroRight
import Definitions.hex_e7.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PairedLiftAtOfIdentity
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

theorem Formalism.MainNotions.ColumnSystems.Pf.paired_lift_at_of_identity {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc : ℝ} (hW : WittIdent) (hT : TestFlatAt1)
    (hSrc : SrcHalfAt1 C0 CYb Cde Ck CD Cb CE1 CE2 13 Ct Cc) (hForm : FormAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc) :
    PairLiftAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc := by sorry
