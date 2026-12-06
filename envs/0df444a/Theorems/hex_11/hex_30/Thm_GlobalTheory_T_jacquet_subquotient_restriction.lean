-- Prove2me | Theorems.hex_11.hex_30.Thm_GlobalTheory_T_jacquet_subquotient_restriction
-- name    : GlobalTheory.T.jacquet_subquotient_restriction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:14:34.111175+00:00
-- url     : https://prove2.me/theorems/1130ab67-1aa1-592b-9535-71f59a15f7dc
-- title:
--   T: jacquet subquotient restriction
-- statement:
--   The T construction uses the jacquet subquotient restriction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetSubquotientRestrictionStatement.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetSubquotientRestrictionStatement.lean#L10-L18

import Mathlib
import Definitions.hex_90.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetSubquotientRestriction
import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_11.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankSB
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_89.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetSubquotientRestrictionStatement
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_44.hex_78.Thm_GlobalTheory_LeviFactor_FinFixed_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.MidJac GlobalTheory.CuspBlock
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacquet_subquotient_restriction : GlobalTheory.Published.BernsteinZelevinskyFiniteness →
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N l n : ℕ) (h : l + n ≤ N)
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → HasFiniteLength π →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (Q : Representation ℂ (GL (Fin n) k) W),
      IsSubquotient Q ((jacU (tripPlace h) π).comp (midHom k l n N)) →
    ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (η : Representation ℂ (GL (Fin n) k) Y) (f : Q.IntertwiningMap η), f ≠ 0 →
      ∃ ρ : GlobalTheory.CuspRep.SmIrr (GL (Fin n) k), IsSubquotient ρ.ρ ((jacU (tripPlace h) π).comp (midHom k l n N)) ∧
        ∃ g : ρ.ρ.IntertwiningMap η, g ≠ 0 := by sorry
