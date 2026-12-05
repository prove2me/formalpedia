-- Prove2me | solution 1 for GlobalTheory.ArchRec.SideAt.phi_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:19.79995+00:00
-- url     : https://prove2.me/submissions/e999bc9e-a77f-486a-afd0-c44a251a4b6f

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_ee.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsRealPlaceActAsFockPolynomials
import Theorems.hex_35.hex_a3.Thm_GlobalTheory_ArchRec_SideAt_bar_mem
import Theorems.hex_7e.hex_15.Thm_GlobalTheory_ArchRec_SideAt_jm_reindex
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
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.SideAt
theorem solution {p q n : ℕ} {ε : Fin n → Bool} {e : Ix p q ≃ Fin n} (h : SignCompat ε e) (br : Bool)
    {Y : Mat p q} (hY : Y ∈ upq p q) : (phi br e Y)ᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * phi br e Y = 0 := by
  have key : ∀ Y' : Mat p q, Y' ∈ upq p q →
      (Matrix.reindex e e Y')ᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * Matrix.reindex e e Y' = 0 := by
    intro Y' hY'
    have hY'' : Y'ᴴ * Jm p q + Jm p q * Y' = 0 := hY'
    rw [jm_reindex h, Matrix.conjTranspose_reindex]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [show (Y'ᴴ * Jm p q).submatrix e.symm e.symm + (Jm p q * Y').submatrix e.symm e.symm =
      (Y'ᴴ * Jm p q + Jm p q * Y').submatrix e.symm e.symm from rfl, hY'']
    rfl
  cases br
  · exact key Y hY
  · exact key _ (bar_mem hY)
