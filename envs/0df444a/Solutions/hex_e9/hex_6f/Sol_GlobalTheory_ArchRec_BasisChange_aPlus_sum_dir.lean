-- Prove2me | solution 1 for GlobalTheory.ArchRec.BasisChange.aPlus_sum_dir
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:56:11.513411+00:00
-- url     : https://prove2.me/submissions/46f1749d-530d-4fd0-a4a0-f671a7b476f1

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_29.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAdaptedBasisUnitarySubstitution
import Theorems.hex_2b.hex_d0.Thm_GlobalTheory_ArchRec_BasisChange_aPlus_add_dir

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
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
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.BasisChange
open GlobalTheory.JointHarm.FMul (lsub lsub_X lsub_one lsub_mul fockL_lsub_adj Jm_mul_Jm Jm_conj)
open scoped Kronecker ComplexOrder
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
  (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (τ : D.what₂.Tau) {sS : Mn S.rank} {sT : Mn T.rank}
  {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
include hψ hθ hf
theorem solution {ι : Type} (t : Finset ι) (z : ι → Matrix (Fin T.rank) (Fin S.rank) ℂ) :
    Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (∑ i ∈ t, z i) f =
      ∑ i ∈ t, Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) (z i) f := by
  classical
  have h0 : Datum.aPlus (heisO ψ S T) θ τ (cplxO sS sT) 0 f = 0 := by
    have key := aPlus_add_dir (sS := sS) (sT := sT) hψ hθ τ hf (0 : Matrix (Fin T.rank) (Fin S.rank) ℂ) 0
    rw [add_zero] at key
    simpa using key
  refine Finset.induction_on t (by simpa using h0) ?_
  intro i t hi ih
  rw [Finset.sum_insert hi, Finset.sum_insert hi, aPlus_add_dir (sS := sS) (sT := sT) hψ hθ τ hf, ih]
