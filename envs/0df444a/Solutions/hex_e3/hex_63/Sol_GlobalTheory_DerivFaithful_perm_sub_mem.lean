-- Prove2me | solution 1 for GlobalTheory.DerivFaithful.perm_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:31:59.366125+00:00
-- url     : https://prove2.me/submissions/f3bd2e61-630b-47fa-a27a-30a38181369c

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
import Theorems.hex_3e.hex_24.Thm_GlobalTheory_DerivFaithful_filt_mono
import Theorems.hex_33.hex_48.Thm_GlobalTheory_DerivFaithful_mul_mem_filt
import Theorems.hex_3a.hex_af.Thm_GlobalTheory_DerivFaithful_span_le_filt_one
import Theorems.hex_cd.hex_4f.Thm_GlobalTheory_DerivFaithful_wordProd_cons
import Theorems.hex_9d.hex_b6.Thm_GlobalTheory_DerivFaithful_wordProd_mem_filt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory
open GlobalTheory.DerivFaithful
variable {U A ι : Type} [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A]
theorem solution (e : ι → U)
    (hcomm : ∀ a b, e a * e b - e b * e a ∈ Submodule.span ℂ (Set.range e))
    {l l' : List ι} (h : l.Perm l') :
    ∀ d, l.length ≤ d + 1 → wordProd e l - wordProd e l' ∈ filt e d := by
  induction h with
  | nil => intro d _; simp
  | cons x h ih =>
    rename_i l₁ l₂
    intro d hd
    rw [wordProd_cons, wordProd_cons, ← mul_sub]
    cases d with
    | zero =>
      have h0 : l₁ = [] := by
        cases l₁ with
        | nil => rfl
        | cons _ _ => simp at hd
      subst h0
      have h0' : l₂ = [] := List.nil_perm.mp h
      subst h0'
      simp
    | succ d =>
      have := mul_mem_filt e (span_le_filt_one e (Submodule.subset_span ⟨x, rfl⟩))
        (ih d (by simp at hd; omega))
      rw [add_comm] at this
      exact this
  | swap x y l =>
    intro d hd
    simp only [wordProd_cons]
    rw [← mul_assoc, ← mul_assoc, ← sub_mul]
    have h1 := span_le_filt_one e (hcomm y x)
    exact filt_mono e (by simp at hd; omega) (mul_mem_filt e h1 (wordProd_mem_filt e l))
  | trans h₁ h₂ ih₁ ih₂ =>
    intro d hd
    have a1 := ih₁ d hd
    have a2 := ih₂ d (by rw [← h₁.length_eq]; exact hd)
    have := Submodule.add_mem _ a1 a2
    simpa using this
