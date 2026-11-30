-- Prove2me | solution 1 for GlobalTheory.AlmostEt.LevDer.exists_der_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:08:20.345133+00:00
-- url     : https://prove2.me/submissions/8442359c-536b-420b-a3a6-9611facadec5

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerEmbeddingInjectiveStatement
import Definitions.hex_7c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribed
import Theorems.hex_11.hex_f6.Thm_GlobalTheory_AlmostEt_LevDer_sqEv_C
import Theorems.hex_ae.hex_2e.Thm_GlobalTheory_AlmostEt_LevDer_sqEv_X
import Theorems.hex_04.hex_4b.Thm_GlobalTheory_AlmostEt_LevDer_fst_sqEv
import Theorems.hex_34.hex_29.Thm_GlobalTheory_AlmostEt_LevDer_exists_evalBivariatePolynomialAt_of_mem_adjoin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.LevDer
open Polynomial TrivSqZeroExt
variable {A S M : Type} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
  [Module Sᵐᵒᵖ M] [IsCentralScalar S M]
namespace GlobalTheory.AlmostEt.LevDer
theorem _root_.solution (z q : S) (μ ν : M)
    (hwd : ∀ f : Polynomial (Polynomial A), ev2 z q f = 0 → sqEv z q μ ν f = 0) :
    ∃ D : S → M, IsDerOn (Algebra.adjoin A {z, q}) D ∧ D z = μ ∧ D q = ν := by
  classical
  let D : S → M := fun x => (sqEv z q μ ν (Function.invFun (ev2 (A := A) z q) x)).snd
  have key : ∀ f : Polynomial (Polynomial A), D (ev2 z q f) = (sqEv z q μ ν f).snd := by
    intro f
    have h1 : ev2 z q (Function.invFun (ev2 (A := A) z q) (ev2 z q f)) = ev2 z q f :=
      Function.invFun_eq ⟨f, rfl⟩
    have h2 := hwd (Function.invFun (ev2 (A := A) z q) (ev2 z q f) - f) (by rw [map_sub, h1, sub_self])
    rw [map_sub, sub_eq_zero] at h2
    show (sqEv z q μ ν (Function.invFun (ev2 (A := A) z q) (ev2 z q f))).snd = _
    rw [h2]
  refine ⟨D, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨f, rfl⟩ := exists_evalBivariatePolynomialAt_of_mem_adjoin z q hx
    obtain ⟨g, rfl⟩ := exists_evalBivariatePolynomialAt_of_mem_adjoin z q hy
    rw [← map_add, key, key, key, map_add, snd_add]
  · intro x hx y hy
    obtain ⟨f, rfl⟩ := exists_evalBivariatePolynomialAt_of_mem_adjoin z q hx
    obtain ⟨g, rfl⟩ := exists_evalBivariatePolynomialAt_of_mem_adjoin z q hy
    rw [← map_mul, key, key, key, map_mul, snd_mul, op_smul_eq_smul, fst_sqEv, fst_sqEv]
  · intro a
    have : algebraMap A S a = ev2 z q (C (C a)) := by simp [ev2]
    rw [this, key, sqEv_C]
    simp
  · have : z = ev2 (A := A) z q (C X) := by simp [ev2]
    rw [this, key, sqEv_C]
    simp
  · have : q = ev2 (A := A) z q X := by simp [ev2]
    rw [this, key, sqEv_X]
    simp
end GlobalTheory.AlmostEt.LevDer
