-- Prove2me | Theorems.hex_0e.hex_54.Thm_GlobalTheory_JumpWin_natAbs_le_of_mem_JJ
-- name    : GlobalTheory.JumpWin.natAbs_le_of_mem_JJ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:14:42.112202+00:00
-- url     : https://prove2.me/theorems/0e54bef0-81f9-5a72-be9c-d6a57c5932ed
-- title:
--   Jump Win: nat Abs le of mem JJ
-- statement:
--   The Jump Win construction uses the nat Abs le of mem JJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionLocalAbove.lean#L78-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionLocalAbove.lean#L78-L87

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

theorem GlobalTheory.JumpWin.natAbs_le_of_mem_JJ (L : SizeData₂ D) (he : JumpAbsoluteBound L) (up : Bool) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ D.R.m) (ρ : D.what₂.Tau) (a : ℤ) (ha : (a : ℚ) ∈ JJ D up j ρ) :
    a.natAbs ≤ ⌊2 * L.sc.b⌋₊ := by sorry
