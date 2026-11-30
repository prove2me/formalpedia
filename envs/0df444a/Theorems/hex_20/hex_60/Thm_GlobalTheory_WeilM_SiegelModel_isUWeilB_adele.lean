-- Prove2me | Theorems.hex_20.hex_60.Thm_GlobalTheory_WeilM_SiegelModel_isUWeilB_adele
-- name    : GlobalTheory.WeilM.SiegelModel.isUWeilB_adele
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:10:33.556839+00:00
-- url     : https://prove2.me/theorems/2060a956-f5f3-596a-a2e7-014e2da886a9
-- title:
--   Siegel Model: is UWeil B adele
-- statement:
--   The Siegel Model construction uses the is UWeil B adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L769-L780
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L769-L780

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel

theorem GlobalTheory.WeilM.SiegelModel.isUWeilB_adele (F : Type) [Field F] [NumberField F] :
    ∃ (_ : LocallyCompactSpace (AdeleRing (𝓞 F) F)) (_ : Invertible (2 : AdeleRing (𝓞 F) F)),
      IsQuad (swapA (AdeleRing (𝓞 F) F)) (1, -1) ∧ ∀ (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ)
      (lam : (AdeleRing (𝓞 F) F × AdeleRing (𝓞 F) F)ˣ →* Circle), Continuous lam →
      IsUWeilB (swapA (AdeleRing (𝓞 F) F)) (adeleClass F) ψ (1, -1) (1 : Matrix Empty Empty _) (1 : Matrix Unit Unit _)
        (darbZero _ _ _ Empty) (lam.comp (h90 (swapA _))) (detOm lam _ _) := by sorry
