-- Prove2me | solution 1 for GlobalTheory.FrameRead.DelStd.ten_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T23:14:59.107934+00:00
-- url     : https://prove2.me/submissions/27843fcd-6933-4cd4-af4a-c27a052d3e71

import Mathlib
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis

set_option autoImplicit false
noncomputable section
open Formalism.L2.Forms

theorem solution {C : Type} [Field C] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {P : ι → Type} [∀ τ, Fintype (P τ)]
    (u : ∀ τ, P τ → MvPolynomial (Fin n × Fin n) C) (a : ∀ τ, P τ → C) :
    (ten fun τ => ∑ j, a τ j • u τ j) = ∑ i : ∀ τ, P τ, (∏ τ, a τ (i τ)) • ten fun τ => u τ (i τ) := by
  unfold ten
  have h1 : ∀ τ, MvPolynomial.rename (Prod.mk τ) (∑ j, a τ j • u τ j)
      = ∑ j, a τ j • MvPolynomial.rename (Prod.mk τ) (u τ j) := by
    intro τ
    simp [map_sum, map_smul]
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_smul]
