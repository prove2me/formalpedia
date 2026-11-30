-- Prove2me | Theorems.hex_1f.hex_b2.Thm_GlobalTheory_Harm_rowDeg_iff_rename
-- name    : GlobalTheory.Harm.rowDeg_iff_rename
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:57:09.675378+00:00
-- url     : https://prove2.me/theorems/1fb22718-1385-5094-a934-99b930697dd2
-- title:
--   Harm: row Deg iff rename
-- statement:
--   The Harm construction uses the row Deg iff rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L90-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L90-L104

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

theorem GlobalTheory.Harm.rowDeg_iff_rename {τ : ι} {i : Fin (dim τ)} {t : {τ // Ψ τ}} {r : Fin p ⊕ Fin q}
    (h : halfRowEquiv hσ hΨ hp hq ⟨τ, i⟩ = (t, r))
    (P : MvPolynomial (Formalism.L2.Pj.Letter ι dim n) K) (d : ℕ) :
    (∀ m ∈ P.support, ∑ b : Fin n, m ⟨τ, i, b⟩ = d) ↔
      IsWeightedHomogeneous (rowInd t r) (rename (typeLetterEquiv hσ hΨ hp hq n) P) d := by sorry
