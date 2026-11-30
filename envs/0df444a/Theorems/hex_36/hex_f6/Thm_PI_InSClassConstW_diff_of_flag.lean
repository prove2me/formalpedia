-- Prove2me | Theorems.hex_36.hex_f6.Thm_PI_InSClassConstW_diff_of_flag
-- name    : PI.InSClassConstW.diff_of_flag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:43:43.102367+00:00
-- url     : https://prove2.me/theorems/36f64592-69d5-56c8-b878-9c0f59aa3adc
-- title:
--   In SClass Const W: diff of flag
-- statement:
--   The In SClass Const W construction uses the diff of flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagClassConstancy/FlagOfInSFRight.lean#L114-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagClassConstancy/FlagOfInSFRight.lean#L114-L151

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.InSClassConstW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.InSClassConstW.diff_of_flag {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {x y : LFlag S r T'}
    {n m : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ F) (hm : m ∈ NLam Λ x)
    (hfr : ∀ a, frame y a = n (m (frame x a))) (hfl : ∀ j, Xflag x j = Xflag F j) :
    (∀ a : Fin r, y.fl.e a - x.fl.e a ∈ Xflag F a.val) ∧ y.fl.z - x.fl.z ∈ Xsp F := by sorry
