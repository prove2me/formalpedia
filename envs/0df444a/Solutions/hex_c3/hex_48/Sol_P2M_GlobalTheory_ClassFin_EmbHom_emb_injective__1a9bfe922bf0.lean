-- Prove2me | solution 1 for P2M_GlobalTheory_ClassFin_EmbHom_emb_injective__1a9bfe922bf0
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:24:03.414333+00:00
-- url     : https://prove2.me/submissions/ddaa2ee8-9e6b-4a2f-a72d-e3ac9bf233d2

import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_bf.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GlFreeAlgebraToSpecialLinearEmbInjectiveHom
import Mathlib
import Mathlib.Tactic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.EmbHom
variable {R A β κ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β]
  [Fintype κ] [DecidableEq κ] (b : Module.Basis β R A)
theorem _root_.solution : Function.Injective (fun g : GL κ A => emb b g)  := by
  intro g g' h
  have h1 : res b (g : Matrix κ κ A) = res b (g' : Matrix κ κ A) := by
    have := congrArg Matrix.toBlocks₁₁ h
    simpa [emb, Matrix.toBlocks_fromBlocks₁₁] using this
  apply Units.ext
  refine Matrix.ext fun i j => Algebra.leftMulMatrix_injective b ?_
  refine Matrix.ext fun s t => ?_
  have := congrFun (congrFun h1 (i, s)) (j, t)
  exact this



