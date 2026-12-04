-- Prove2me | solution 1 for UpperTheory.V.Af.TrData.Classifies.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:28:06.604871+00:00
-- url     : https://prove2.me/submissions/3202c77f-162a-4eb7-93e8-db11acb6399f

import Mathlib
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CongruenceNumberRankThree
import Definitions.hex_f0.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Classifies
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N
open UpperTheory UpperTheory.V UpperTheory.V.Af
open UpperTheory.V.Af.TrData
variable {q e : ℕ}
namespace UpperTheory.V.Af.TrData
namespace Classifies
theorem _root_.solution {Γ : Type} [Group Γ] {l : ℕ} [Fact l.Prime] {D D' : TrData q e} {ι : Qbar l ≃+* ℂ} {g : Γ}
    {P P' : (Γ →* GL (Fin 3) (Qbar l)) → Prop} (h : D.Classifies ι g P) (h' : D'.Classifies ι g P') :
    (D.sum D').Classifies ι g fun r => P r ∨ P' r := by
  classical
  obtain ⟨cl, h1, h2⟩ := h
  obtain ⟨cl', h1', h2'⟩ := h'
  let F : {r // P r ∨ P' r} → D.S ⊕ D'.S :=
    fun r => if hr : P r.1 then Sum.inl (cl ⟨r.1, hr⟩) else Sum.inr (cl' ⟨r.1, r.2.resolve_left hr⟩)
  have e1 : ∀ r (hr : P r.1), F r = Sum.inl (cl ⟨r.1, hr⟩) := fun r hr => dif_pos hr
  have e2 : ∀ r (hr : ¬ P r.1), F r = Sum.inr (cl' ⟨r.1, r.2.resolve_left hr⟩) := fun r hr => dif_neg hr
  refine ⟨F, fun r r' (H : F r = F r') => ?_, fun r => ?_⟩
  · by_cases hr : P r.1 <;> by_cases hr' : P r'.1
    · rw [e1 r hr, e1 r' hr'] at H; exact h1 _ _ (Sum.inl.inj H)
    · rw [e1 r hr, e2 r' hr'] at H; cases H
    · rw [e2 r hr, e1 r' hr'] at H; cases H
    · rw [e2 r hr, e2 r' hr'] at H; exact h1' _ _ (Sum.inr.inj H)
  · change _ = ι.symm (Sum.elim D.t D'.t (F r))
    by_cases hr : P r.1
    · rw [e1 r hr]; exact h2 ⟨r.1, hr⟩
    · rw [e2 r hr]; exact h2' ⟨r.1, _⟩
end Classifies
end UpperTheory.V.Af.TrData
