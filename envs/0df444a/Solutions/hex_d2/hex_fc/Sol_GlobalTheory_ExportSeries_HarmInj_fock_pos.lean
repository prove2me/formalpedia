-- Prove2me | solution 1 for GlobalTheory.ExportSeries.HarmInj.fock_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:04:24.868482+00:00
-- url     : https://prove2.me/submissions/af2b7a2d-054c-487f-96ba-104bf458e9a9

import Mathlib
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunction
import Theorems.hex_b5.hex_3a.Thm_Formalism_L2_Col_fockL_self
import Theorems.hex_bc.hex_33.Thm_Formalism_L2_Col_fockN_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.HarmInj
open GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig
namespace GlobalTheory.ExportSeries.HarmInj
theorem _root_.solution {σ : Type} (f : MvPolynomial σ ℂ) (h : fockL f f = 0) : f = 0 := by
  by_contra hf
  have h1 := Formalism.L2.Col.fockN_pos f hf
  rw [Formalism.L2.Col.fockL_self] at h
  exact absurd (Complex.ofReal_eq_zero.1 h) h1.ne'
end GlobalTheory.ExportSeries.HarmInj
