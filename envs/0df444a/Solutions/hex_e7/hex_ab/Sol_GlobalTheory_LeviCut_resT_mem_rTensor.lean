-- Prove2me | solution 1 for GlobalTheory.LeviCut.resT_mem_rTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:56.361772+00:00
-- url     : https://prove2.me/submissions/15523406-6d55-4763-9ad9-5d76a9e77cb0

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionLatticeTensorOfSubstitutionSt
import Theorems.hex_4b.hex_bd.Thm_P2M_GlobalTheory_LeviCut_bidet_map__529da4d86043
import Theorems.hex_af.hex_88.Thm_GlobalTheory_LeviCut_phiL_psiL
import Theorems.hex_1b.hex_fb.Thm_GlobalTheory_LeviCut_phiL_map
import Theorems.hex_61.hex_53.Thm_GlobalTheory_LeviCut_mul_mem_range_rTensor
import Theorems.hex_f5.hex_c3.Thm_Formalism_GradedWeylDivisibility_bidetMem
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_68.hex_af.Thm_Formalism_GradedWeylDivisibility_standardMonomialSpanDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut
theorem _root_.solution (hS : SubstMem) (p q : ℕ) (ν : Fin (p + q) → ℕ)
    (f : MvPolynomial (Fin (p + q) × Fin (p + q)) ℤ) (hf : f ∈ dualWeyl ℤ (p + q) (p + q) ν) :
    resT ℤ p q f ∈ LinearMap.range (LinearMap.rTensor (MvPolynomial (Fin q × Fin q) ℤ)
      (dualWeyl ℤ p p (fun i => ν (Fin.castAdd q i))).subtype) := by
  have hg : aeval (psiL p q) (map (C : ℤ →+* MvPolynomial (Fin q × Fin q) ℤ) f) ∈
      dualWeyl (MvPolynomial (Fin q × Fin q) ℤ) p p (fun i => ν (Fin.castAdd q i)) := by
    refine hS (MvPolynomial (Fin q × Fin q) ℤ) p (p + q) (Fin.castAdd q) (Fin.strictMono_castAdd q) (psiL p q)
      ?_ ?_ ?_ ν _ (dualWeylMap ℤ _ C _ _ ν f hf)
    · intro a s; simp [psiL]
    · intro x s hx
      induction x using Fin.addCases with
      | left a => exact absurd ⟨a, rfl⟩ hx
      | right b => simp [psiL]
    · intro x y hy
      induction y using Fin.addCases with
      | left s => exact absurd ⟨s, rfl⟩ hy
      | right t =>
        induction x using Fin.addCases with
        | left a => exact ⟨0, by simp [psiL]⟩
        | right b => exact ⟨X (b, t), by simp [psiL]⟩
  rw [standardMonomialSpanDomain] at hg
  rw [← phiL_psiL]
  refine Submodule.span_induction (p := fun g _ => phiL p q g ∈ LinearMap.range
    (LinearMap.rTensor (MvPolynomial (Fin q × Fin q) ℤ) (dualWeyl ℤ p p (fun i => ν (Fin.castAdd q i))).subtype))
    ?_ ?_ ?_ ?_ hg
  · rintro g ⟨K, sz, hsz, I, hsh, rfl⟩
    rw [← bidet_map' (C : ℤ →+* MvPolynomial (Fin q × Fin q) ℤ), phiL_map]
    exact ⟨⟨bideterminant ℤ sz hsz I, hsh ▸ bidetMem ℤ p p K sz hsz I⟩ ⊗ₜ 1, rfl⟩
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro u x _ hx
    rw [smul_eq_C_mul, map_mul]
    have : phiL p q (C u) = 1 ⊗ₜ u := by simp [phiL]
    rw [this]; exact mul_mem_range_rTensor _ u _ hx
end GlobalTheory.LeviCut
