-- Prove2me | Theorems.hex_1d.hex_4a.Thm_P2M_GlobalTheory_ProdFactor_integrable_factor__96c4b82eaf58
-- name    : P2M_GlobalTheory_ProdFactor_integrable_factor__96c4b82eaf58
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:45:16.815157+00:00
-- url     : https://prove2.me/theorems/1d4a4812-b33b-5bbd-a122-d0087ab933fe
-- title:
--   P2 M Global Theory Prod Factor integrable factor  96c4b82eaf58: P2 M Global Theory Prod Factor integrable factor  96c4b82eaf58
-- statement:
--   The P2 M Global Theory Prod Factor integrable factor  96c4b82eaf58 construction uses the P2 M Global Theory Prod Factor integrable factor  96c4b82eaf58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegrableOfIntegrableProdOfContinuous.lean#L100-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegrableOfIntegrableProdOfContinuous.lean#L100-L114

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_4a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableOfIntegrableProdOfContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.MainNotions.S
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.ProdFactor

theorem P2M_GlobalTheory_ProdFactor_integrable_factor__96c4b82eaf58 {ι : Type} [Fintype ι] {n : ℕ} (ε : ι → Fin n → Bool) {H : ι → Type}
    [∀ v, NormedAddCommGroup (H v)] [∀ v, InnerProductSpace ℂ (H v)]
    (σ : ∀ v, Matrix (Fin n) (Fin n) ℂ → (H v →L[ℂ] H v)) (w : ∀ v, H v) (d : ι → ℝ)
    (hU : ∀ v, IsURepOn (UJset (ε v)) (σ v)) (hw : ∀ v, ‖w v‖ = 1) (hd : ∀ v, d v ≠ 0)
    (h : Integrable (fun g : ∀ v, Formalism.REAL.UJ (ε v) =>
      ((∏ v, d v : ℝ) : ℂ) * star (∏ v, coefOn (ε := ε v) (σ v) (w v) (w v) (g v)))
      (Measure.pi fun v => Formalism.REAL.muG (ε v))) (v : ι) :
    Integrable (fun g => (d v : ℂ) * star (coefOn (ε := ε v) (σ v) (w v) (w v) g)) (Formalism.REAL.muG (ε v)) := by sorry

alias «GlobalTheory».«ProdFactor».«integrable_factor'» := P2M_GlobalTheory_ProdFactor_integrable_factor__96c4b82eaf58
