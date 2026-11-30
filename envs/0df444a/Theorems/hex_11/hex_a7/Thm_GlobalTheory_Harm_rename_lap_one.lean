-- Prove2me | Theorems.hex_11.hex_a7.Thm_GlobalTheory_Harm_rename_lap_one
-- name    : GlobalTheory.Harm.rename_lap_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:57:09.572118+00:00
-- url     : https://prove2.me/theorems/11a7c141-b4be-58a7-8a8a-635d1f5609a1
-- title:
--   Harm: rename lap one
-- statement:
--   The Harm construction uses the rename lap one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L51-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L51-L66

import Mathlib
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open GlobalTheory GlobalTheory.Harm
variable {ι : Type} {σ : ι → ι} {Ψ : ι → Prop} {dim : ι → ℕ} {p q : ℕ}
  (hσ : Function.Involutive σ) (hΨ : ∀ τ, ¬ Ψ τ ↔ Ψ (σ τ))
  (hp : ∀ τ, Ψ τ → dim τ = p) (hq : ∀ τ, Ψ τ → dim (σ τ) = q) (n : ℕ)
variable {n}
variable {K : Type} [Field K]

theorem GlobalTheory.Harm.rename_lap_one {τ : ι} (h : Ψ τ) (i : Fin (dim τ)) (j : Fin (dim (σ τ)))
    (P : MvPolynomial (Formalism.L2.Pj.Letter ι dim n) K) :
    rename (typeLetterEquiv hσ hΨ hp hq n) (Formalism.L2.Pj.lap dim n K 1 τ (σ τ) i j P) =
      laplacian ⟨τ, h⟩ (i.cast (hp _ h)) (j.cast (hq _ h))
        (rename (typeLetterEquiv hσ hΨ hp hq n) P) := by sorry
