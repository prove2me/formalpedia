-- Prove2me | solution 3 for GlobalTheory.ConjFinArch.smul_tmul_AF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:43:45.079302+00:00
-- url     : https://prove2.me/submissions/ecc1ec6d-ff9b-4a8e-9a2e-0aa9dee5463a

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DarbouxModelAlgebraicVectorsLeAdelicSchwartzStatement
import Definitions.hex_89.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchSupportedSmulConjugateUnitarySubOneEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ConjFinArch
variable {D : D7}
theorem solution (r a : AF D.host.F) (y : D.host.E) :
    r • (a ⊗ₜ[D.host.F] y) = (r * a) ⊗ₜ[D.host.F] y := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold D.host.F; first | rfl | ring | abel | norm_num | simp_all | grind)
