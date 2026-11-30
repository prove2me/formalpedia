-- Prove2me | Theorems.hex_01.hex_df.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_eq_uniformizer_smul_of_level_one
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.eq_uniformizer_smul_of_level_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:56:14.800157+00:00
-- url     : https://prove2.me/theorems/01df593a-3ec5-5fbb-9da6-df7a231ae7c9
-- title:
--   truncated Series Data: eq uniformizer smul of level one
-- statement:
--   The truncated Series Data construction uses the eq uniformizer smul of level one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqUniformizerSmulOfLevelOne.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqUniformizerSmulOfLevelOne.lean#L21-L25

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_7e.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsTruncIff
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerSmulOfLevelOne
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

theorem Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.eq_uniformizer_smul_of_level_one (T : LocLat G Qp LL O) (i : ZMod n) {ζ : W.DD T} (hD : Formalism.MainNotions.CrystallineLiftingInputs.DL W T i ζ)
    (h1 : Formalism.MainNotions.CrystallineLiftingInputs.InPN W T 1 ζ) : ∃ z', Formalism.MainNotions.LiftingTheory.InNΔi W T i z' ∧ ζ = W.π₀ • z' := by sorry
