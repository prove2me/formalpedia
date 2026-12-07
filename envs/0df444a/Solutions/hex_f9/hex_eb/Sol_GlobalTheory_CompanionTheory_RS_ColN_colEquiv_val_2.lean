-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RS.ColN.colEquiv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:43:29.686398+00:00
-- url     : https://prove2.me/submissions/f7b69420-28a1-4bd3-8401-a5f85c7f198d

import Mathlib
import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableInnerIBlkU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS GlobalTheory.CompanionTheory.RS.ColN
open PositivityTheory.AdelicQuotientData
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
theorem solution (m : ℕ) (c : UnipotentBlockColumnIndex k m m → E) (γ : ({γ | GlobalTheory m γ} : Set (GL (Fin k) E))) :
    (colEquiv m (c, γ)).1 = blkU c * γ.1 := by 
  rfl
