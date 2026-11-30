-- Prove2me | Theorems.hex_38.hex_31.Thm_GlobalTheory_EX_window_scale_bounds
-- name    : GlobalTheory.EX.window_scale_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:57:26.285556+00:00
-- url     : https://prove2.me/theorems/38318a7e-3b81-5b3d-95dc-882230b5f392
-- title:
--   EX: window scale bounds
-- statement:
--   The EX construction uses the window scale bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowSizeWSizeBmSizeXpp.lean#L13-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowSizeWSizeBmSizeXpp.lean#L13-L132

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_55.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConstMulRpowMulLogPowLeRpow
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodTopCountLeConstMulLog
import Definitions.hex_38.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeWSizeBmSizeXpp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX

theorem GlobalTheory.EX.window_scale_bounds (eps : ℝ) (he : 0 < eps) (he' : eps < 1 / 52) (C : FC) (cD ch : ℝ) :
    ∃ x0 : ℝ, ∀ (D : D7) (L : SizeData₂ D), L.sc.eps = eps → x0 ≤ L.sc.x → Val C cD ch L →
      2 ≤ L.sc.x ∧ Real.sqrt L.sc.b ≤ L.sc.w'' D.R.n ∧ L.etaSz + 1 ≤ L.sc.w'' D.R.n ∧
      L.sc.w'' D.R.n ≤ L.sc.b' ∧ L.sc.b' ≤ L.sc.b ∧ ∀ t, (L.bT t : ℝ) + L.sc.b' / L.sc.x ≤ L.sc.b := by sorry
