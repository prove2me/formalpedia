-- Prove2me | Theorems.hex_43.hex_54.Thm_GlobalTheory_JumpSets_count_key
-- name    : GlobalTheory.JumpSets.count_key
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:14:00.678782+00:00
-- url     : https://prove2.me/theorems/43542a51-10fb-5315-8d1c-7fec3cd25924
-- title:
--   Jump Sets: count key
-- statement:
--   The Jump Sets construction uses the count key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L1064-L1098
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L1064-L1098

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Classical
variable {D : D7}

theorem GlobalTheory.JumpSets.count_key {L : SizeData₂ D} {j : ℕ} {ρ : D.what₂.Tau} (hF : JFacts L j ρ) (J : Multiset ℤ) (sg : ℚ)
    (cτ c : ℤ) (up : Bool) (hsU : up = true → sg = 1) (hsD : up = false → sg = -1)
    (hJ : J.map (fun n : ℤ => (n : ℚ)) = (PPm D j ρ).map (fun p => sg * p + cτ))
    (hc : (c : ℚ) = sg * (-sz D j ρ) - c0 D + cτ) (a : ℤ) :
    ((J.count (a + c) : ℕ) : ℤ) = if (a : ℚ) ∈ JJ D up j ρ then 1 else 0 := by sorry
