-- Prove2me | Theorems.hex_30.hex_90.Thm_GlobalTheory_K4_topRoot_pow
-- name    : GlobalTheory.K4.topRoot_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:13:23.736487+00:00
-- url     : https://prove2.me/theorems/30902dd6-3d73-5cc4-8b7f-29206e7770f4
-- title:
--   K4: top Root pow
-- statement:
--   The K4 construction uses the top Root pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsPrimitiveRootTopZeta.lean#L141-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsPrimitiveRootTopZeta.lean#L141-L147

import Mathlib
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Mdl
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ GlobalTheory.NeedB GlobalTheory.KEdge
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
attribute [local instance] algMdl

theorem GlobalTheory.K4.topRoot_pow (X : Tower Ω ε) (M : ℕ) {m : ℕ} (hm : m ≠ 0) {w : X.K} (hw : w ∈ topL X M) :
    topRoot X M m w ^ m = algebraMap (topL X M) (topBar X M) ⟨w, hw⟩ := by sorry
