-- Prove2me | Theorems.hex_39.hex_ab.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_superconn_eq_zero
-- name    : GlobalTheory.TorsionForm.Pullback.Tensorial.superconn_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:47:39.408104+00:00
-- url     : https://prove2.me/theorems/39ab0974-f227-4c14-b0b1-c22b10a0a3e0
-- title:
--   Tensorial: superconn eq zero
-- statement:
--   The Tensorial construction uses the superconn eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L99-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L99-L124

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.Tensorial
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Pullback.Tensorial.superconn_eq_zero (τ' : E' → Matrix (Fin g) (Fin g) ℂ) (h' : Pt E' g → ℝ) (β : Fin n → E')
    (u : ℝ) (R : Pt E' g → Ext (n + n + g)) (P : Pt E' g) (A Ab : E → Ext (n + n + g))
    (ψ : Fin n → E' →L[ℂ] E) (hA : ∀ v w, A (v + w) = A v + A w)
    (hAI : ∀ v, A (Complex.I • v) = Complex.I • A v) (hAb : ∀ v w, Ab (v + w) = Ab v + Ab w)
    (hAbI : ∀ v, Ab (Complex.I • v) = -Complex.I • Ab v) (hψ : ∀ i k, ψ i (β k) = ψ k (β i))
    (hR0 : R P = 0)
    (hR : ∀ w : Pt E' g, fderiv ℝ R P w =
      ∑ i, (wedge (dt g i) (A (ψ i w.1)) + wedge (dtb g i) (Ab (ψ i w.1)))) :
    superconn τ' h' β u R P = 0 := by sorry
