-- Prove2me | solution 2 for PositivityTheory.Rg.Cz.kgA_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:45:35.095584+00:00
-- url     : https://prove2.me/submissions/a3e9bc1f-01bb-4ce3-8d05-2ad107e0739b

import Definitions.hex_1e.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgCoordAtEmbOfNe
import Definitions.hex_20.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgLieOpComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (π : CuspSub E a) (Ξ : AlgRep E a) (σ : ℝ)
theorem solution (X : Lie E a) : kgA π Ξ σ X = (lieOp π X).rTensor _ + (-(σ / 2 : ℂ) * kgT X) • 1 := by 
  rfl
