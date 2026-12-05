-- Prove2me | solution 1 for GlobalTheory.ArchRec.SignedRename.coeff_ren
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:19:05.609998+00:00
-- url     : https://prove2.me/submissions/40880c22-b021-4117-af8f-8665f91aec1e

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_66.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialIsoUnitaryPair
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialIsoGradedIsometry
import Theorems.hex_36.hex_1c.Thm_GlobalTheory_ArchRec_SignedRename_ren_monomial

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
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.SignedRename
open MvPolynomial
variable {ι κ : Type} (σ : ι ≃ κ) (s : ι → ℂ)
theorem solution (k : ι →₀ ℕ) (P : MvPolynomial ι ℂ) :
    coeff (k.mapDomain σ) (ren σ s P) = (k.prod fun v n => s v ^ n) * coeff k P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [ren_monomial, coeff_monomial, coeff_monomial]
    by_cases hm : m = k
    · subst hm
      simp
    · rw [if_neg hm, if_neg (fun h => hm (Finsupp.mapDomain_injective σ.injective h)), mul_zero]
  | add P Q hP hQ => rw [map_add, coeff_add, coeff_add, hP, hQ, mul_add]
