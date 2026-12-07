-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SmoothRep.KCurve.atPlace_star
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:27:28.159548+00:00
-- url     : https://prove2.me/submissions/8ad7eaf9-785f-42bc-8a0e-aaf36afa5343

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_48.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsTestZero
import Definitions.hex_be.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneParameterSubgroupExists
import Definitions.hex_89.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryExponentialPathExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CompanionTheory.SmoothRep
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothRep GlobalTheory.CompanionTheory.SmoothRep.KCurve
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
theorem solution (w : InfinitePlace E) (x : Matrix (Fin a) (Fin a) (Cinf E)) :
    atPlace w (star x) = star (atPlace w x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
