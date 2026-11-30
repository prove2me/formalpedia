-- Prove2me | Theorems.hex_15.hex_53.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_smulSeries_eq_coeff_delta
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.smulSeries_eq_coeff_delta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:43:02.714771+00:00
-- url     : https://prove2.me/theorems/15531d81-b078-514a-984a-10c6393e4444
-- title:
--   Local Length Bound: smul Series eq coeff delta
-- statement:
--   The Local Length Bound construction uses the smul Series eq coeff delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/IdempotentMemInvariantsLetter.lean#L591-L603
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/IdempotentMemInvariantsLetter.lean#L591-L603

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.WachCoordinates Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.smulSeries_eq_coeff_delta {m : ℤ} {e : ℤ → V} (he : LB m e) {M : ℤ} (hv : ∀ s < M, s ≠ 0 → e s = 0)
    (g : PowerSeries LL) {J : ℕ} (hg : ∀ j < J, coeff j g = 0) (R : ℕ) (hR : (R : ℤ) < M + J) :
    smulS g e R = coeff R g • e 0 := by sorry
