-- Prove2me | Theorems.hex_0a.hex_28.Thm_GlobalTheory_TorsionForm_FlatAcyc_Cross_dbarF_dbarAdjF_add
-- name    : GlobalTheory.TorsionForm.FlatAcyc.Cross.dbarF_dbarAdjF_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:30.468438+00:00
-- url     : https://prove2.me/theorems/0a28c141-afc8-4a94-bf79-b939510a4985
-- title:
--   Cross: dbar F dbar Adj F add
-- statement:
--   The Cross construction uses the dbar F dbar Adj F add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedDbarPartialCommutation.lean#L31-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedDbarPartialCommutation.lean#L31-L103

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_c6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDbarPartialCommutation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.Cross

theorem GlobalTheory.TorsionForm.FlatAcyc.Cross.dbarF_dbarAdjF_add {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (ψ : (Fin g → ℂ) → ℂ)
    (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (hf : Differentiable ℝ f) (hψ : Differentiable ℝ ψ)
    (hf01 : ∀ v, Differentiable ℝ (fun z => d01 f z v)) (hf10 : ∀ v, Differentiable ℝ (fun z => d10 f z v))
    (hψ10 : ∀ v, Differentiable ℝ (fun z => d10 ψ z v))
    (hmix : ∀ z v w, d01 (fun z' => d10 f z' v) z w = d10 (fun z' => d01 f z' w) z v)
    (z : Fin g → ℂ) :
    dbarF (dbarAdjF G ψ f) z + dbarAdjF G ψ (dbarF f) z =
      -(∑ a, ∑ c, G a c • (d10 (fun z' => d01 f z' (ev c)) z (ev a) + d10 ψ z (ev a) • d01 f z (ev c))) -
      ∑ a, ∑ c, ∑ d, (G a c * d01 (fun z' => d10 ψ z' (ev a)) z (ev d)) •
        wedge (dzb 0 d) (contr (dzb 0 c) (f z)) := by sorry
