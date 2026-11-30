-- Prove2me | Theorems.hex_2b.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_smulS_zero_split
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.smulS_zero_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:35:51.390338+00:00
-- url     : https://prove2.me/theorems/2b54cced-877a-5480-a490-b54976034647
-- title:
--   Local Length Bound: smul S zero split
-- statement:
--   The Local Length Bound construction uses the smul S zero split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/SmulSZeroSplit.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/SmulSZeroSplit.lean#L16-L26

import Mathlib
import Definitions.hex_61.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsExpSmulA
import Definitions.hex_85.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ZpowNeOneOfClose
import Definitions.hex_74.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSZeroSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL' : Type} [Field LL'] {V : Type} [AddCommGroup V] [Module LL' V]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.smulS_zero_split {Fil : ℤ → Submodule LL' V} (hFa : Antitone Fil) {M : ℤ} {f : ℤ → V}
    (hf : LB M f) (hneg : ∀ k : ℤ, k < 0 → f k ∈ Fil (-k)) (g : PowerSeries LL') :
    smulS g f 0 - PowerSeries.constantCoeff g • f 0 ∈ Fil 1 := by sorry
