-- Prove2me | Theorems.hex_05.hex_e7.Thm_Formalism_L2_SG_Count_points_bound_of_volumeCountGeometryConditions
-- name    : Formalism.L2.SG.Count.points_bound_of_volumeCountGeometryConditions
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:45:24.876783+00:00
-- url     : https://prove2.me/theorems/05e72036-6ebb-5f67-9638-9e81057098b2
-- title:
--   Count: points bound of volume Count Geometry Conditions
-- statement:
--   The Count construction uses the points bound of volume Count Geometry Conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/ExplicitFormulaBoundHolds.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/ExplicitFormulaBoundHolds.lean#L57-L65

import Definitions.hex_c6.hex_49.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures
import Definitions.hex_d2.hex_7a.Def_Formalism_FlagUnipotentLattices_FinalTr
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Count
open MeasureTheory NumberField
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.SG

theorem Formalism.L2.SG.Count.points_bound_of_volumeCountGeometryConditions : ∃ c' cb : ℝ, 0 < c' ∧ 0 < cb ∧ ∀ Cd Cq Cv A Cb cε : ℝ, 1 ≤ Cd → 0 ≤ Cq → 16 * Cq ≤ Cd →
    1 ≤ Cv → 1 ≤ A → 0 < cε → cε ≤ 1 / 90000 →
    ∃ (n₁ : ℕ) (C₂ : ℝ), ∀ (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (C : ℝ), n₁ ≤ n₀ → C₂ ≤ C → adm2 D → DiscreteSeriesDecayBound D →
      LocalProjectorRealPlace D → Conclusion2 D n₀ A Cb → DistTri → VolumeCountGeometryConditions n₀ A C cb cε Cv Cd Cq → PointsLemma D n₀ A C c' cb := by sorry
