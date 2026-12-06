-- Prove2me | solution 1 for GlobalTheory.ClosedFiniteMeasure.finMu_of_covolume
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:56:43.059483+00:00
-- url     : https://prove2.me/submissions/cb6ed7f0-da37-4dc1-b6c3-331ef9556487

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_8d.hex_7a.Def_Development_AbelianVarietyTheory_PublishedTheorems_DefiniteCompactness_ExistsCompactOfDefinite
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsContinuousGramSchmidt
import Definitions.hex_06.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_UpperTriangularPreservesDiagonalIff
import Definitions.hex_4b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFLtTopOfIsCompact
import Definitions.hex_12.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DetNeZeroOfIsOrth
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnRmul
import Definitions.hex_a9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuOfFiniteCovolume
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_e7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuOfCovolume
import Theorems.hex_cf.hex_81.Thm_GlobalTheory_ClosedDiscontinuity_propDisc_closed
import Theorems.hex_ae.hex_a6.Thm_GlobalTheory_FiniteCovolume_finMu_of_finite_covolume
import Theorems.hex_bb.hex_45.Thm_GlobalTheory_FrameMeasureClosed_measInv_holds
import Theorems.hex_69.hex_d3.Thm_GlobalTheory_GramSchmidtCont_exists_continuous_gramSchmidt
import Theorems.hex_32.hex_cf.Thm_GlobalTheory_SatFin_muF_sat_lt_top
import Theorems.hex_20.hex_e9.Thm_GlobalTheory_UnitaryFrames_unitary_group_frames
import Theorems.hex_ec.hex_eb.Thm_GlobalTheory_UnitaryInvMeasure_invMeas
import Theorems.hex_9c.hex_18.Thm_GlobalTheory_isOrth_rmul_iff_unitary_diagonal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.ClosedFiniteMeasure
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution :
    (∀ (r : ℕ) (X : Data E r) (H : Subgroup (X.Ψ → GL (Fin r) ℂ)), (∀ g, g ∈ H ↔ X.IsUnitaryC fun τ => (g τ : Matrix (Fin r) (Fin r) ℂ)) → ∀ [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure], ∃ Ω : Set H, MeasurableSet Ω ∧ ν Ω < ⊤ ∧ ∀ g : H, ∃ γ : GL (Fin r) E, IsUStab X.Gm X.Λ γ ∧ ∃ w ∈ Ω, ∀ τ : X.Ψ, (((g : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = (γ : Matrix (Fin r) (Fin r) E).map τ.1 * (((w : X.Ψ → GL (Fin r) ℂ) τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) → (∀ (r : ℕ) (X : Data E r), FinMu X) := by
  intro hcov
  exact GlobalTheory.FiniteCovolume.finMu_of_finite_covolume hcov GlobalTheory.UnitaryFrames.unitary_group_frames
    (GlobalTheory.UnitaryInvMeasure.invMeas GlobalTheory.FrameMeasureClosed.measInv_holds
      GlobalTheory.GramSchmidtCont.exists_continuous_gramSchmidt GlobalTheory.isOrth_rmul_iff_unitary_diagonal
      (GlobalTheory.SatFin.muF_sat_lt_top GlobalTheory.FrameMeasureClosed.measInv_holds)
      GlobalTheory.UnitaryFrames.unitary_group_frames.2)
    GlobalTheory.ClosedDiscontinuity.propDisc_closed
