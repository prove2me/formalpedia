-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoForms.smul_mem_relOm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:38.294347+00:00
-- url     : https://prove2.me/submissions/d3272bb4-f132-454e-96a4-4895ae71cf0b

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
import Theorems.hex_04.hex_b3.Thm_GlobalTheory_CompanionTheory_OntoForms_smul_form
import Theorems.hex_1c.hex_8f.Thm_GlobalTheory_CompanionTheory_OntoForms_span_forms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {a : ℕ}
namespace GlobalTheory.CompanionTheory.OntoForms
theorem _root_.solution (I : Ideal A) {c : A} (hc : c ∈ I) (ω : Om K A a) :
    c • ω ∈ relOm K I a := by
  have hω : ω ∈ Submodule.span K {ω : Om K A a | ∃ g₀ g, ω = form K g₀ g} := by
    rw [span_forms]; trivial
  induction hω using Submodule.span_induction with
  | mem x h =>
    obtain ⟨g₀, g, rfl⟩ := h
    rw [smul_form]
    exact Submodule.subset_span ⟨_, g, Or.inl (I.mul_mem_right _ hc), rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul k x _ hx =>
    rw [smul_comm]
    exact Submodule.smul_of_tower_mem _ k hx
end GlobalTheory.CompanionTheory.OntoForms
