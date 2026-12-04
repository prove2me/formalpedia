-- Prove2me | Theorems.hex_30.hex_f9.Thm_GlobalTheory_DegCnt_FixedSpaceCount_fixLat_le
-- name    : GlobalTheory.DegCnt.FixedSpaceCount.fixLat_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:49:40.80227+00:00
-- url     : https://prove2.me/theorems/30f9cc77-f9b9-5973-b7a2-3a32d5e1052c
-- title:
--   Fixed Space Count: fix Lat le
-- statement:
--   The Fixed Space Count construction uses the fix Lat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountIsometryPairsWithGivenFixedSpace.lean#L137-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountIsometryPairsWithGivenFixedSpace.lean#L137-L139

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticeMeanCountBound
import Definitions.hex_6d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardEmbeddedDataWithGivenFixedLatticeStatement
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedLatticeInfEqAndPairingOfIsometryStatement
import Definitions.hex_ce.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantOrderCommonFixedLatticeEmbeddedDataStatement
import Definitions.hex_71.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIsometriesFixingSubspaceDefiniteLatticesLeStatement
import Definitions.hex_d2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardSublatticesIndexFixedTraceLeStatement
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountIsometryPairsWithGivenFixedSpace
import Theorems.hex_2c.hex_ae.Thm_GlobalTheory_DegCnt_DatCount_fixLat_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.FixedSpaceCount
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [StarRing K]
omit [FiniteDimensional K V]

theorem GlobalTheory.DegCnt.FixedSpaceCount.fixLat_le {H : HermSpace K V} {g : ℕ} {L₀ : Submodule (𝓞 K) V} {j x : ℕ}
    {d : Submodule (𝓞 K) V × Submodule (𝓞 K) (V × V)} (hd : IsDat H g L₀ j x d) : fixLat d.2 ≤ L₀ := by sorry
