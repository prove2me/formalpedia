-- Prove2me | Theorems.hex_26.hex_54.Thm_GlobalTheory_LamTie_TrueList_exists_unit_conj
-- name    : GlobalTheory.LamTie.TrueList.exists_unit_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:20:53.097475+00:00
-- url     : https://prove2.me/theorems/2654e98a-7a78-5787-a451-e53bd9e712f6
-- title:
--   True List: exists unit conj
-- statement:
--   The True List construction uses the exists unit conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTwoReadings.lean#L22-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTwoReadings.lean#L22-L50

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_8b.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistBaseCoefficientRingResidueFieldFinite
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsValueTiedOfIsToricElt
import Definitions.hex_e1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LambdaDataAtSide
import Definitions.hex_fd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLeConjugateSplit
import Definitions.hex_b3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitsInCMFieldPlaceBelowOfCompletelySplit
import Definitions.hex_ff.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricLam0UnitaryTrivOnMaxRealSubfield
import Definitions.hex_c0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorExponentAtPlaces
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwoReadings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LamTie GlobalTheory.LamTie.TrueList
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.Euler GlobalTheory.CMVal.Euler.SplitPair GlobalTheory.LamTie.ConjLevel
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.LamTie.TrueList.exists_unit_conj [IsCMField E] {χ : HChar E} (hF : TrivOnF χ) {v : HeightOneSpectrum (OF E)} (hs : Splits v)
    {P P' : HeightOneSpectrum (𝓞 E)} (hP : Over P v) (hP' : Over P' v) (hne : P ≠ P') (u : (P'.adicCompletion E)ˣ)
    (hu : Valued.v (u : P'.adicCompletion E) = 1) :
    ∃ u' : (P.adicCompletion E)ˣ, Valued.v (u' : P.adicCompletion E) = 1 ∧ χ.loc P u' * χ.loc P' u = 1 := by sorry
