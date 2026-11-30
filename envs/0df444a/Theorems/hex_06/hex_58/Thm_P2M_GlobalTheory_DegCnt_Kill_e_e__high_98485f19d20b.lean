-- Prove2me | Theorems.hex_06.hex_58.Thm_P2M_GlobalTheory_DegCnt_Kill_e_e__high_98485f19d20b
-- name    : P2M_GlobalTheory_DegCnt_Kill_e_e__high_98485f19d20b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:10:11.825485+00:00
-- url     : https://prove2.me/theorems/06580048-11de-5bbe-ba55-761556f3904e
-- title:
--   P2 M Global Theory Deg Cnt Kill e e  high 98485f19d20b: P2 M Global Theory Deg Cnt Kill e e  high 98485f19d20b
-- statement:
--   The P2 M Global Theory Deg Cnt Kill e e  high 98485f19d20b construction uses the P2 M Global Theory Deg Cnt Kill e e  high 98485f19d20b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairIdealKillsDiscriminantModules.lean#L168-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairIdealKillsDiscriminantModules.lean#L168-L172

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.Kill
open GlobalTheory.DegCnt.IdealPow GlobalTheory.DegCnt.BlockMinor GlobalTheory.DegCnt.FrameCramer GlobalTheory.DegCnt.Monomial GlobalTheory.UnimodQuot
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem P2M_GlobalTheory_DegCnt_Kill_e_e__high_98485f19d20b (N : NF H r) (a b : Fin r) (ha : N.j ≤ a.val) :
    H.B (N.F.e a.castSucc) (N.F'.e b.castSucc) = 0 := by sorry

alias «GlobalTheory».«DegCnt».«Kill».«e_e'_high» := P2M_GlobalTheory_DegCnt_Kill_e_e__high_98485f19d20b
