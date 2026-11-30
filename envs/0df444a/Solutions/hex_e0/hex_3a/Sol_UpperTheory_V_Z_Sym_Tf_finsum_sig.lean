-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Tf.finsum_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:11:03.103639+00:00
-- url     : https://prove2.me/submissions/c221b9e7-8ffd-461e-8a55-d8cdf9c3bc0c

import Definitions.hex_5b.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_IsGenEig
import Definitions.hex_24.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Tf
variable {Γ Y V : Type} [Group Γ] [MulAction Γ Y] [AddCommGroup V] [Module ℂ V]
namespace UpperTheory.V.Z.Sym.Tf
theorem _root_.solution {I : Type} {A : I → Type} (F : (Σ i, A i) → ℂ) (h : (Function.support F).Finite) :
    ∑ᶠ a, F a = ∑ᶠ i, ∑ᶠ x, F ⟨i, x⟩ := by
  classical
  set s := h.toFinset with hs
  let t := s.image Sigma.fst
  let u : ∀ i, Finset (A i) := fun i => s.preimage (Sigma.mk i) sigma_mk_injective.injOn
  have hsub : Function.support F ⊆ ↑(t.sigma u) := by
    intro a ha
    have ha' : a ∈ s := by simpa [s] using ha
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, t, u, Finset.mem_image,
      Finset.mem_preimage]
    exact ⟨⟨a, ha', rfl⟩, ha'⟩
  rw [finsum_eq_sum_of_support_subset F hsub, Finset.sum_sigma]
  rw [finsum_eq_sum_of_support_subset (s := t)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro x hx
    simpa [u, s] using hx
  · intro i hi
    obtain ⟨x, hx⟩ : ∃ x, F ⟨i, x⟩ ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hi (by simp [hc])
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨i, x⟩, by simpa [s] using hx, rfl⟩)
end UpperTheory.V.Z.Sym.Tf
