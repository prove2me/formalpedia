-- Prove2me | solution 1 for GlobalTheory.PD.rB_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:32:20.751411+00:00
-- url     : https://prove2.me/submissions/260bbc36-5549-4b5b-8e04-8512c90d92e4

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_06.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoverRingLocalizationChart
import Definitions.hex_78.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardOpenCoordinateRingIsFractionRingIsNoetheStatement
import Definitions.hex_49.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStandardOpenCoordinateRingIffLocalizationCharStatement
import Definitions.hex_e1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAffineOpenRingPolynomialEquivStatement
import Definitions.hex_ef.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryChartHodgeMatrix
import Theorems.hex_0e.hex_fd.Thm_GlobalTheory_T_standardOpenCoordinateRing_isFractionRing_isNoetherianRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.PD
variable {k : Type} [Field k] {F K : Type} [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K]
  [IsScalarTower k F K] {d : ℕ} {x : Fin (d + 1) → F}
namespace GlobalTheory.PD
theorem _root_.solution (h : IsFinCover k K x) {I : Finset (Fin (d + 1))} {i : Fin (d + 1)} (hi : i ∈ I) :
    IsFractionRing (rB k K x I) K := by
  haveI := h.fin
  haveI : IsFractionRing (rA k x I) F := (GlobalTheory.T.standardOpenCoordinateRing_isFractionRing_isNoetherianRing k F d x h.pd I ⟨i, hi⟩).1
  exact integralClosure.isFractionRing_of_finite_extension F K
end GlobalTheory.PD
