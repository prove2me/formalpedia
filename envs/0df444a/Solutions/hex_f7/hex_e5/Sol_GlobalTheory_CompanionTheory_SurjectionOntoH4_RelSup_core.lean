-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:07:45.907881+00:00
-- url     : https://prove2.me/submissions/8c069a94-bb98-4c68-83dd-6f18caa6d8ef

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_83.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialMemExceptionalIdeal
import Definitions.hex_fa.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImage
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_monL_sum
import Theorems.hex_70.hex_9d.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_D_eq
import Theorems.hex_89.hex_aa.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_incl_mon
import Theorems.hex_3d.hex_29.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_monomial_mem_exceptional_ideal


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
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.LaurentD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
theorem _root_.solution {S : Finset (Fin d)} (g : Gam n d) {a : ℕ} (w : Fin a → Gam n d)
    (hw : ∀ i, w i ∈ (cone S : AddSubmonoid (Gam n d)))
    (hc : g - ∑ i, w i ∈ (cone S : AddSubmonoid (Gam n d)))
    (hrel : 1 ≤ tdeg (g - ∑ i, w i) ∨ ∃ i k, (S = ∅ ∨ k ∈ S) ∧ w i = oneE (Sum.inr k)) :
    ∃ ω ∈ relOm K (I0 n K S) a, omMap (incl le_top) a ω =
      monL K g • exteriorPower.ιMulti (Lr K n d) a fun i => lam K (w i) := by
  refine ⟨form K (mon K _ hc) (fun i => mon K (w i) (hw i)), Submodule.subset_span ⟨_, _, ?_, rfl⟩, ?_⟩
  · rcases hrel with h | ⟨i, k, hk, h⟩
    · exact Or.inl (monomial_mem_exceptional_ideal S _ hc h)
    · exact Or.inr ⟨i, Ideal.subset_span ⟨k, hk, by simp only [h]⟩⟩
  · rw [omMap_form]
    simp only [incl_mon]
    change monL K _ • exteriorPower.ιMulti (Lr K n d) a (fun i => KaehlerDifferential.D K (Lr K n d) (monL K (w i))) = _
    simp only [D_eq]
    have h := (exteriorPower.ιMulti (Lr K n d) a (M := Ω[Lr K n d⁄K])).toMultilinearMap.map_smul_univ
      (fun i => monL K (w i)) (fun i => lam K (w i))
    have h' : exteriorPower.ιMulti (Lr K n d) a (fun i => monL K (w i) • lam K (w i)) =
        (∏ i, monL K (w i)) • exteriorPower.ιMulti (Lr K n d) a (fun i => lam K (w i)) := h
    rw [h', smul_smul, monL_sum, ← monL_add', sub_add_cancel]
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
