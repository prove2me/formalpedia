-- Prove2me | Theorems.hex_2c.hex_01.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_mapOrthXQ
-- name    : PI.UnitaryGroupMassFormula.ScalEquivGen.mapOrthXQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:22:33.356911+00:00
-- url     : https://prove2.me/theorems/2c019d4d-64a5-5f5c-a08f-501141bdd997
-- title:
--   Scal Equiv Gen: map Orth XQ
-- statement:
--   The Scal Equiv Gen construction uses the map Orth XQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGeneral/ScalarFactorEqOneOfLe.lean#L99-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGeneral/ScalarFactorEqOneOfLe.lean#L99-L108

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalEquivGen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T' : E} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}

theorem PI.UnitaryGroupMassFormula.ScalEquivGen.mapOrthXQ (hi : β ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (h : ∀ j, (Xflag F' j).map (β : S.V →ₗ[E] S.V) = Xflag F'' j)
    {x : S.V} (hx : x ∈ orth S (Xsp F')) : β x ∈ orth S (Xsp F'') := by sorry
