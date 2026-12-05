-- Prove2me | solution 1 for GlobalTheory.ArchRec.JointTransfer.skew_mem_upq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:17:11.235632+00:00
-- url     : https://prove2.me/submissions/774c6244-6779-4f94-b253-0957fddaec5f

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_40.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockJointHarmonicVectorsIffPolynomials
import Theorems.hex_48.hex_0d.Thm_GlobalTheory_ArchRec_JointTransfer_eab_conjTranspose
import Theorems.hex_a8.hex_51.Thm_GlobalTheory_ArchRec_JointTransfer_jm_comm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.JointTransfer
theorem solution {p q : ℕ} {i j : Ix p q} (h : i.isLeft = j.isLeft) : Eab i j - Eab j i ∈ upq p q := by
  simp only [upq, Set.mem_setOf_eq, Matrix.conjTranspose_sub, eab_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
    jm_comm h, jm_comm h.symm]
  abel
