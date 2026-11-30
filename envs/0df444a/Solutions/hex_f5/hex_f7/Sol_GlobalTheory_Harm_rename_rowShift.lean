-- Prove2me | solution 1 for GlobalTheory.Harm.rename_rowShift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:31:34.104284+00:00
-- url     : https://prove2.me/submissions/cf5ed410-177c-489e-bfbc-998822f508a9

import Mathlib
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Theorems.hex_ca.hex_82.Thm_GlobalTheory_Harm_typeLetterEquiv_apply
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_Harm_letterEquiv_symm_xVar
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_Harm_letterEquiv_symm_yVar
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_xVar
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_yVar
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.pairingMatrix_apply



set_option autoImplicit false
open MvPolynomial NumberField
open GlobalTheory GlobalTheory.Harm
variable {ι : Type} {σ : ι → ι} {Ψ : ι → Prop} {dim : ι → ℕ} {p q : ℕ}
  (hσ : Function.Involutive σ) (hΨ : ∀ τ, ¬ Ψ τ ↔ Ψ (σ τ))
  (hp : ∀ τ, Ψ τ → dim τ = p) (hq : ∀ τ, Ψ τ → dim (σ τ) = q) (n : ℕ)
variable {n}
variable {K : Type} [Field K]
namespace GlobalTheory.Harm
theorem _root_.solution {τ : ι} {i i' : Fin (dim τ)} {t : {τ // Ψ τ}} {r r' : Fin p ⊕ Fin q}
    (h : halfRowEquiv hσ hΨ hp hq ⟨τ, i⟩ = (t, r')) (h' : halfRowEquiv hσ hΨ hp hq ⟨τ, i'⟩ = (t, r))
    (s : K) (P : MvPolynomial (Formalism.L2.Pj.Letter ι dim n) K) :
    rename (typeLetterEquiv hσ hΨ hp hq n) (Formalism.L2.Pj.rowShift dim n K τ i i' s P) =
      rowAdd t r r' s (rename (typeLetterEquiv hσ hΨ hp hq n) P) := by
  classical
  have key : (rename (typeLetterEquiv hσ hΨ hp hq n)).comp (Formalism.L2.Pj.rowShift dim n K τ i i' s) =
      (rowAdd t r r' s).comp (rename (typeLetterEquiv hσ hΨ hp hq n)) := by
    refine MvPolynomial.algHom_ext fun ℓ => ?_
    simp only [AlgHom.comp_apply, rename_X, Formalism.L2.Pj.rowShift, aeval_X]
    split_ifs with hl
    · obtain ⟨b, rfl⟩ := hl
      simp only [map_add, map_mul, rename_C, rename_X]
      rw [typeLetterEquiv_apply hσ hΨ hp hq h b, typeLetterEquiv_apply hσ hΨ hp hq h' b,
        rowAdd_X_self]
    · rw [rename_X]
      rcases hx : typeLetterEquiv hσ hΨ hp hq n ℓ with ⟨t0, r0, k0⟩
      refine (rowAdd_X_of_ne r s k0 fun ⟨h1, h2⟩ => hl ⟨k0, ?_⟩).symm
      apply (typeLetterEquiv hσ hΨ hp hq n).injective
      rw [hx, typeLetterEquiv_apply hσ hΨ hp hq h k0, h1, h2]
  exact DFunLike.congr_fun key P
end GlobalTheory.Harm
