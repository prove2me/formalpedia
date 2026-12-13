-- Prove2me | solution 2 for CompositionAlgebra.hermCongr_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.582019+00:00
-- url     : https://prove2.me/submissions/a3204e63-979c-400d-99ae-e7cf55365393

import Mathlib
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C]
variable {D : Type w} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D]
variable {ι : Type v} [Fintype ι]
theorem solution {f : C ≃ₗ[ℝ] D} (hf : IsCompIso f) (A : HermMat ι C) :
    ((hermCongr (ι := ι) hf A : HermMat ι D) : Matrix ι ι D) = (A : Matrix ι ι C).map f := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold map; first | rfl | simp_all | ring | omega | grind | aesop)
