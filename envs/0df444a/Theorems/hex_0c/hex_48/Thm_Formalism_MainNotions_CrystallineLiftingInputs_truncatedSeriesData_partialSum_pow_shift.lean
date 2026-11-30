-- Prove2me | Theorems.hex_0c.hex_48.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_partialSum_pow_shift
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.partialSum_pow_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:58:08.827617+00:00
-- url     : https://prove2.me/theorems/0c483662-37f5-524d-90e2-d264f9b0e180
-- title:
--   truncated Series Data: partial Sum pow shift
-- statement:
--   The truncated Series Data construction uses the partial Sum pow shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqUniformizerSmulOfLevelOne.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqUniformizerSmulOfLevelOne.lean#L30-L38

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_7e.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsTruncIff
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerSmulOfLevelOne
import Theorems.hex_3e.hex_4d.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_P0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.partialSum_pow_shift (T : LocLat G Qp LL O) (K t : ℕ) (c : ℕ → W.DD T) :
    ∑ y ∈ Finset.range K, ((PD.p : ℕ) : O) ^ (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K + t - Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y) •
      (W.π₀ ^ y • c y) = ((PD.p : ℕ) : O) ^ t • P0 W T K c := by sorry
