-- Prove2me | Theorems.hex_43.hex_f1.Thm_Formalism_MainNotions_GlobalTheoryTheory_tuSize_fam
-- name    : Formalism.MainNotions.GlobalTheoryTheory.tuSize_fam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:43:49.457665+00:00
-- url     : https://prove2.me/theorems/43f1525f-8c1f-5f1e-901f-26c7522dd23f
-- title:
--   Global Theory Theory: tu Size fam
-- statement:
--   The Global Theory Theory construction uses the tu Size fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1163-L1167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1163-L1167

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.GlobalTheoryTheory.tuSize_fam {eps : ℝ} (Fm : FamP eps) (C x0 : ℝ)
    (h : ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x,
      StandardLattice.Conclusion5₂ (Fm.D x i) (Fm.L x i).sc (max 5 (Fm.CYL + 1)) C)
    (hC : C ≤ Fm.CTu) : TuSize Fm := by sorry
