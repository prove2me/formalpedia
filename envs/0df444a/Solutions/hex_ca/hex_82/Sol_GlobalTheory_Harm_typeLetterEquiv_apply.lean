-- Prove2me | solution 1 for GlobalTheory.Harm.typeLetterEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:44:52.933348+00:00
-- url     : https://prove2.me/submissions/96a8c2f9-a1ab-4967-88ff-b2d7246575a2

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
namespace GlobalTheory.Harm
theorem _root_.solution {τ : ι} {i : Fin (dim τ)} {t : {τ // Ψ τ}} {r : Fin p ⊕ Fin q}
    (h : halfRowEquiv hσ hΨ hp hq ⟨τ, i⟩ = (t, r)) (b : Fin n) :
    typeLetterEquiv hσ hΨ hp hq n ⟨τ, i, b⟩ = (t, r, b) := by
  show Equiv.prodAssoc _ _ _ (halfRowEquiv hσ hΨ hp hq ⟨τ, i⟩, b) = (t, r, b)
  rw [h]
  rfl
end GlobalTheory.Harm
