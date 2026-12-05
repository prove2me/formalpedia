-- Prove2me | solution 1 for GlobalTheory.IntTerm.Transp.liesAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:41.357615+00:00
-- url     : https://prove2.me/submissions/6d39f004-e343-4972-8d40-99731b6dcb5c

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Theorems.hex_64.hex_71.Thm_GlobalTheory_IntTerm_Relevant_mul
import Theorems.hex_b3.hex_d7.Thm_GlobalTheory_IntTerm_LiesAt_mul
import Theorems.hex_2e.hex_e5.Thm_GlobalTheory_IntTerm_Transp_symm
import Theorems.hex_bc.hex_17.Thm_GlobalTheory_IntTerm_Transp_pairM_eq
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f9.hex_4f.Thm_GlobalTheory_SgGlob_IsoRig_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable [NumberField E] {σ : E →+* E} {n r g : ℕ} {J s : Matrix (Fin n) (Fin n) E}
  {P P' A B C : Matrix (Fin n) (Fin (r + 1)) E} {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Λ Λ' Λ'' M : Submodule (𝓞 E) (Fin n → E)} {T T' : E}
namespace GlobalTheory.IntTerm
namespace Transp
theorem _root_.solution (hJ : IsUnit J.det) (h : Transp σ J P Λ A Λ' B) (w : Formalism.MainNotions.S.Point E (r + 1)) :
    LiesAt w (pairM σ J B P) ↔ LiesAt w (pairM σ J A P) := by
  obtain ⟨a, u, ha, hu, e⟩ := h.pairM_eq
  obtain ⟨b, v, hb, hv, f⟩ := (h.symm hJ).pairM_eq
  exact ⟨fun k => f ▸ k.mul hb hv, fun k => e ▸ k.mul ha hu⟩
end Transp
end GlobalTheory.IntTerm
