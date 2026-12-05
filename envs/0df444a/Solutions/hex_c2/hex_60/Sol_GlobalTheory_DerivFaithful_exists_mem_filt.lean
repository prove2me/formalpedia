-- Prove2me | solution 1 for GlobalTheory.DerivFaithful.exists_mem_filt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:24:03.201567+00:00
-- url     : https://prove2.me/submissions/1a81dbc8-e85d-4340-a626-032ea266aedf

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
theorem solution (e : ι → U) (hgen : Algebra.adjoin ℂ (Set.range e) = ⊤) (u : U) :
    ∃ d, u ∈ filt e d := by
  have mono : ∀ {d d' : ℕ}, d ≤ d' → filt e d ≤ filt e d' := fun h =>
    Submodule.span_mono fun _ ⟨l, hl, hu⟩ => ⟨l, hl.trans h, hu⟩
  have mulm : ∀ {i j : ℕ} {x y : U}, x ∈ filt e i → y ∈ filt e j → x * y ∈ filt e (i + j) := by
    intro i j x y hx hy
    have hm : x * y ∈ filt e i * filt e j := Submodule.mul_mem_mul hx hy
    unfold GlobalTheory.DerivFaithful.filt at hm ⊢
    rw [Submodule.span_mul_span] at hm
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨a, ⟨l, hl, rfl⟩, b, ⟨l', hl', rfl⟩, rfl⟩
    refine ⟨l ++ l', by simp only [List.length_append]; omega, ?_⟩
    simp [GlobalTheory.DerivFaithful.wordProd]
  have hu : u ∈ Algebra.adjoin ℂ (Set.range e) := by rw [hgen]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, Submodule.subset_span ⟨[i], le_rfl, by simp [GlobalTheory.DerivFaithful.wordProd]⟩⟩
  | algebraMap c =>
    refine ⟨0, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], le_rfl, by simp [GlobalTheory.DerivFaithful.wordProd]⟩)
  | add x y _ _ hx hy =>
    obtain ⟨d, hd⟩ := hx
    obtain ⟨d', hd'⟩ := hy
    exact ⟨max d d', Submodule.add_mem _ (mono (le_max_left _ _) hd) (mono (le_max_right _ _) hd')⟩
  | mul x y _ _ hx hy =>
    obtain ⟨d, hd⟩ := hx
    obtain ⟨d', hd'⟩ := hy
    exact ⟨d + d', mulm hd hd'⟩
