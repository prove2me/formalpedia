-- Prove2me | solution 1 for GlobalTheory.DerivFaithful.wordProd_cons
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:13:17.409052+00:00
-- url     : https://prove2.me/submissions/9ae7e4dc-a0c9-441c-a7aa-c20bb1f98154

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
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
theorem solution (e : ι → U) (k : ι) (l : List ι) :
    wordProd e (k :: l) = e k * wordProd e l := by
  simp [GlobalTheory.DerivFaithful.wordProd]
