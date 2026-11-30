-- Prove2me | Theorems.hex_30.hex_1d.Thm_P2M_Formalism_MainNotions_Gaps_MI_stdForm_apply__57b2847a5347
-- name    : P2M_Formalism_MainNotions_Gaps_MI_stdForm_apply__57b2847a5347
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:22:46.841649+00:00
-- url     : https://prove2.me/theorems/301dc315-12a5-443e-b0cf-a0ffeb29cfea
-- title:
--   P2 M Formalism Main Notions Gaps MI std Form apply  57b2847a5347: P2 M Formalism Main Notions Gaps MI std Form apply  57b2847a5347
-- statement:
--   The P2 M Formalism Main Notions Gaps MI std Form apply  57b2847a5347 construction uses the P2 M Formalism Main Notions Gaps MI std Form apply  57b2847a5347 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralClass.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralClass.lean#L17-L18

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_4d.hex_de.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_ClassRepsDefinite
import Definitions.hex_df.hex_21.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassBasic
import Definitions.hex_40.hex_22.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
variable (K : Type) [Field K] [NumberField K] [StarRing K]

theorem P2M_Formalism_MainNotions_Gaps_MI_stdForm_apply__57b2847a5347 (n : ℕ) (x y : Fin n → K) :
    stdForm K n x y = ∑ i, star (x i) * y i := by sorry

alias «Formalism».«MainNotions».«Gaps».«MI».«stdForm_apply'» := P2M_Formalism_MainNotions_Gaps_MI_stdForm_apply__57b2847a5347
