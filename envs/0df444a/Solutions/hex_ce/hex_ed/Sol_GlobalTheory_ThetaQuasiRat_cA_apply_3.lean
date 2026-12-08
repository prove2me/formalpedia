-- Prove2me | solution 3 for GlobalTheory.ThetaQuasiRat.cA_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:27:54.621352+00:00
-- url     : https://prove2.me/submissions/273604ca-15a0-41b9-bf9a-c77fc8e34fc8

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ThetaQuasiRat
theorem solution (D : D7) (a : AF D.host.F ⊗[D.host.F] D.host.E) :
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig a = cA D a := by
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
  | (try unfold GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA; try unfold D.sp.cm.sig; first | rfl | simp_all | ring | omega | grind | aesop)
