-- Prove2me | solution 1 for GlobalTheory.CovRep.tup_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:43:45.855073+00:00
-- url     : https://prove2.me/submissions/28932e14-2eae-4d41-8dd7-e14a1f6c36aa

import Mathlib
import Definitions.hex_03.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TupMemLatT
import Definitions.hex_08.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRepOfMatrixTuplePadicBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.CovRep
variable {l : ℕ} [Fact l.Prime]
theorem solution {Γ : Type} [Group Γ] {a m : ℕ} (ρs : Fin m → (Γ →* GL (Fin a) (Om l))) (g : Γ) :
    GlobalTheory.TraceConjugationCover.tup ρs g⁻¹ = fun k => (((ρs k g)⁻¹ : GL (Fin a) (Om l)) : Matrix (Fin a) (Fin a) (Om l)) := by
  funext k
  simp [GlobalTheory.TraceConjugationCover.tup]
