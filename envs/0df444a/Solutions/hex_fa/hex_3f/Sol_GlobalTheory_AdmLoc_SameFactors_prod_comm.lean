-- Prove2me | solution 1 for GlobalTheory.AdmLoc.SameFactors.prod_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:11:06.52982+00:00
-- url     : https://prove2.me/submissions/36fcaf02-3128-41cb-8bb9-0ce9143a53c4

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc
variable {R : Type} [Ring R]
variable {M M' A A' C C' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']
namespace GlobalTheory.AdmLoc
namespace SameFactors
theorem _root_.solution (hA : IsFiniteLength R A) (hC : IsFiniteLength R C) :
    SameFactors R (A × C) (C × A) :=
  ((SameFactors.refl hA).prod (SameFactors.refl hC)).congr (LinearEquiv.refl _ _) (LinearEquiv.prodComm R A C)
end SameFactors
end GlobalTheory.AdmLoc
