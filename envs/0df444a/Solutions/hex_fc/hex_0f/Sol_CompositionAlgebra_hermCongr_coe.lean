-- Prove2me | solution 1 for CompositionAlgebra.hermCongr_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:44:41.95784+00:00
-- url     : https://prove2.me/submissions/1c44c913-3d59-42eb-8624-7bdbd38aaac4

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
namespace CompositionAlgebra
theorem _root_.solution {f : C ≃ₗ[ℝ] D} (hf : IsCompIso f) (A : HermMat ι C) :
    ((hermCongr (ι := ι) hf A : HermMat ι D) : Matrix ι ι D) = (A : Matrix ι ι C).map f := rfl
end CompositionAlgebra
