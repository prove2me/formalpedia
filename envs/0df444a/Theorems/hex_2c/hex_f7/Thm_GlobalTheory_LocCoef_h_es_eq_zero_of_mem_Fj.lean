-- Prove2me | Theorems.hex_2c.hex_f7.Thm_GlobalTheory_LocCoef_h_es_eq_zero_of_mem_Fj
-- name    : GlobalTheory.LocCoef.h_es_eq_zero_of_mem_Fj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:32:39.135145+00:00
-- url     : https://prove2.me/theorems/2cf74719-7a71-599f-99b8-3ec289954543
-- title:
--   Loc Coef: h es eq zero of mem Fj
-- statement:
--   The Loc Coef construction uses the h es eq zero of mem Fj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagStepLocallyStandardDualCoeffIntegral.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagStepLocallyStandardDualCoeffIntegral.lean#L9-L23

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_3c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalIsotropicFlagMovesStepIntoPrevStatement
import Definitions.hex_bc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagStepLocallyStandardDualCoeffIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S
open GlobalTheory GlobalTheory.LocCoef

theorem GlobalTheory.LocCoef.h_es_eq_zero_of_mem_Fj {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E]
    [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] {M : Formalism.MainNotions.S.Loc.Model F E} {V : Type}
    [AddCommGroup V] [Module E V] {H : Formalism.MainNotions.S.Loc.HermSp M V} {r : ℕ} (Fr : Formalism.MainNotions.S.LocNG.FrameD H r)
    (a : Fin r) (u : V) (hu : u ∈ Fr.Fj a.val) : H.h u (Fr.es a) = 0 := by sorry
