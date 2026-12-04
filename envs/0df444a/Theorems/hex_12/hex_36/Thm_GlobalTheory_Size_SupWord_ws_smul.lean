-- Prove2me | Theorems.hex_12.hex_36.Thm_GlobalTheory_Size_SupWord_ws_smul
-- name    : GlobalTheory.Size.SupWord.ws_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:12:52.575021+00:00
-- url     : https://prove2.me/theorems/1236bb73-2cdc-52a3-84b8-30e199f1fa1c
-- title:
--   Sup Word: ws smul
-- statement:
--   The Sup Word construction uses the ws smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SupNormWordSumSubLeAndDerivativeCost.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SupNormWordSumSubLeAndDerivativeCost.lean#L38-L40

import Mathlib
import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_36.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DRhoSumAndSobOLe
import Definitions.hex_b0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupNormWordSumSubLeAndDerivativeCost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.MixedTerm
open scoped ENNReal
open GlobalTheory GlobalTheory.Size GlobalTheory.Size.SupWord
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OrientedHeis
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {f f' : WO V W → ℂ}
  {p : (WO V W → ℂ) → ℝ≥0∞}

theorem GlobalTheory.Size.SupWord.ws_smul (hp : ∀ (c : ℂ) g, p (c • g) = ‖c‖ₑ * p g) (k : ℕ) (c : ℂ) (f : WO V W → ℂ) :
    wordSum (heisDer ψ θ) p k (c • f) = ‖c‖ₑ * wordSum (heisDer ψ θ) p k f := by sorry
