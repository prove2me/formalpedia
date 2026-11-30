-- Prove2me | solution 1 for GlobalTheory.CellOrbInt.ae_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:28:14.353409+00:00
-- url     : https://prove2.me/submissions/f62738a1-db65-4657-a7f7-e31e81e10e1e

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_4d.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaContOn
import Definitions.hex_d3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNonneg
import Definitions.hex_53.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgue
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
import Theorems.hex_2b.hex_a0.Thm_GlobalTheory_CellOrbInt_ae_of_weil
import Theorems.hex_c8.hex_78.Thm_GlobalTheory_CellOrbInt_meas_pairSet
import Theorems.hex_f2.hex_57.Thm_GlobalTheory_CellOrbInt_ae_pairMeas
import Theorems.hex_25.hex_c1.Thm_GlobalTheory_CellOrbInt_mem_N_of_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellOrbInt
variable {k r : ℕ}
namespace GlobalTheory.CellOrbInt
theorem _root_.solution (L : LocBessel k r) {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    {μR : Measure (Mt k r)} {ν : Measure (PairSp k r)} (hR : IsHaarOn (RStab k r γ) μR)
    (hQ : IsOrbQuot L γ μR ν) : ∀ᵐ p ∂ν, p ∈ pairSet L := by
  refine ae_of_weil (pairMeas L) ν μR (fun x p => stabAct γ (Matrix.of x) p) _ (meas_pairSet L) (ae_pairMeas L)
    hR.2.1 hQ ?_
  have aR : ∀ᵐ y ∂μR, Matrix.of y ∈ RStab k r γ := by rw [ae_iff]; exact hR.2.2.1
  filter_upwards [aR] with a ha p hp
  exact ⟨hp.1, mem_N_of_mul ha.1 hp.2.1, hp.2.2.1, mem_N_of_mul ha.2 hp.2.2.2⟩
end GlobalTheory.CellOrbInt
