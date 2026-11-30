-- Prove2me | Theorems.hex_17.hex_e0.Thm_GlobalTheory_JumpWin_zero_not_mem_JW
-- name    : GlobalTheory.JumpWin.zero_not_mem_JW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:23:55.294922+00:00
-- url     : https://prove2.me/theorems/17e0446e-9d53-4810-b600-39add44d2ee5
-- title:
--   Jump Win: zero not mem JW
-- statement:
--   The Jump Win construction uses the zero not mem JW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionLocalAbove.lean#L59-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionLocalAbove.lean#L59-L76

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_5a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionLocalAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
noncomputable section
open GlobalTheory GlobalTheory.JumpWin
variable {D : D7}
open AdmissibleParameterJ

theorem GlobalTheory.JumpWin.zero_not_mem_JW (L : SizeData₂ D) (hc : jcCondition L) (up : Bool) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ D.R.m)
    (ρ : D.what₂.Tau) : (0 : ℚ) ∉ JW D up j ρ := by sorry
