-- Prove2me | Theorems.hex_3a.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_mInt_le_of_abs_le_b89e41c36e78
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_mInt_le_of_abs_le_b89e41c36e78
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:10:36.749052+00:00
-- url     : https://prove2.me/theorems/3aca22b1-233c-58b7-942f-20780f694843
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error m Int le of abs le b89e41c36e78: P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error m Int le of abs le b89e41c36e78
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error m Int le of abs le b89e41c36e78 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error m Int le of abs le b89e41c36e78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L71-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L71-L90

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
variable {e e' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_mInt_le_of_abs_le_b89e41c36e78 [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (V : Set X)
    (Φ : Fin e → LocPot X) (hpot : ∀ i, IsPotential A (Φ i)) (hnn : ∀ i, FormNonneg A V (Φ i))
    (hAn : A.IsAnalyticSubset Vᶜ) (hint : interior Vᶜ = ∅) {g f : X → ℝ}
    (hg : MIntegrable A Φ g) (hf : MIntegrable A Φ f) (K c : ℝ)
    (hle : ∀ x ∈ V, |g x| ≤ c * f x + K) :
    mInt A Φ g ≤ K * mInt A Φ (fun _ => 1) + c * mInt A Φ f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«GreenMassError».«mInt_le_of_abs_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_mInt_le_of_abs_le_b89e41c36e78
