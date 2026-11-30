-- Prove2me | Theorems.hex_27.hex_ce.Thm_Formalism_HC_Der_Rd_adjoin_top
-- name    : Formalism.HC.Der.Rd.adjoin_top
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:04:24.097054+00:00
-- url     : https://prove2.me/theorems/27cebd94-e09b-4368-8c5e-49e241808640
-- title:
--   Rd: adjoin top
-- statement:
--   The Rd construction uses the adjoin top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/RdDiff.lean#L86-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/RdDiff.lean#L86-L97

import Mathlib
import Definitions.hex_4a.hex_77.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_RdDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Polynomial ArithmeticFunction
noncomputable section
open Formalism Formalism.HC Formalism.HC.Der Formalism.HC.Der.Rd
variable {N : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {N} ℚ L] {ζ : L}
  (hζ : IsPrimitiveRoot ζ N) (E : Type*) [Field E] [NumberField E] [Algebra E L]
include hζ
set_option maxHeartbeats 800000

theorem Formalism.HC.Der.Rd.adjoin_top : Algebra.adjoin E {ζ} = ⊤ := by sorry
