-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowDictPf.fdegOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:37:41.827158+00:00
-- url     : https://prove2.me/submissions/03dd88b4-1913-4c50-8732-935b33fc05af

import Mathlib
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_10.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictCore
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GoodRecipPf
import Definitions.hex_b8.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ReductionConjugacy
import Definitions.hex_d4.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ReductionExists
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RConvFExistsPf
import Definitions.hex_82.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Closed
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_3a.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_CoefLocG
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowDictPf
open Formalism.L2.SG.RowDict
variable {D : D7} (X : HidaSetting D)
open Formalism.MainNotions.S
namespace Formalism.L2.SG.Pf.RowDictPf
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {d : ℝ} (h : IsFdeg (Formalism.REAL.muG ε) σ d) {w : H} (hw : w ≠ 0) :
    fdegOf (Formalism.REAL.muG ε) σ w = d := by
  obtain ⟨hd, hS⟩ := h
  obtain ⟨-, hI⟩ := hS w w w w
  have e1 : ∀ g : Formalism.REAL.UJ ε, coefOn (ε := ε) σ w w g * star (coefOn (ε := ε) σ w w g) =
      ((‖coefOn (ε := ε) σ w w g‖ ^ 2 : ℝ) : ℂ) := fun g => by
    rw [← starRingEnd_apply, RCLike.mul_conj]
    push_cast
    rfl
  simp_rw [e1] at hI
  rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K] at hI
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hR : ∫ g, ‖coefOn (ε := ε) σ w w g‖ ^ 2 ∂(Formalism.REAL.muG ε) = ‖w‖ ^ 4 / d := by
    have h2 : ((∫ g, ‖coefOn (ε := ε) σ w w g‖ ^ 2 ∂(Formalism.REAL.muG ε) : ℝ) : ℂ) = ((‖w‖ ^ 4 / d : ℝ) : ℂ) := by
      rw [hI]
      change ((‖w‖ : ℂ)) ^ 2 * ((‖w‖ : ℂ)) ^ 2 / (d : ℂ) = _
      push_cast
      ring
    exact_mod_cast h2
  unfold fdegOf
  rw [hR]
  field_simp
end Formalism.L2.SG.Pf.RowDictPf
