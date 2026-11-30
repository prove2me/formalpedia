-- Prove2me | Theorems.hex_09.hex_ca.Thm_P2M_GlobalTheory_DegCnt_InnerIndex_gidx_of_le__68728b2cdd38
-- name    : P2M_GlobalTheory_DegCnt_InnerIndex_gidx_of_le__68728b2cdd38
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:08:55.36584+00:00
-- url     : https://prove2.me/theorems/09ca1ef8-a226-5068-9593-55e9ec2a1908
-- title:
--   P2 M Global Theory Deg Cnt Inner Index gidx of le  68728b2cdd38: P2 M Global Theory Deg Cnt Inner Index gidx of le  68728b2cdd38
-- statement:
--   The P2 M Global Theory Deg Cnt Inner Index gidx of le  68728b2cdd38 construction uses the P2 M Global Theory Deg Cnt Inner Index gidx of le  68728b2cdd38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagPairInnerLatticeIndicesAndGenerators.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagPairInnerLatticeIndicesAndGenerators.lean#L34-L36

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_09.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeQuotientGensAndIntermediateCount
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxSupRight
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
import Definitions.hex_a6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairInnerLatticeIndicesAndGenerators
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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.InnerIndex
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

theorem P2M_GlobalTheory_DegCnt_InnerIndex_gidx_of_le__68728b2cdd38 {A B : Submodule R W} (h : B ≤ A) : gidx A B = idx A B := by sorry

alias «GlobalTheory».«DegCnt».«InnerIndex».«gidx_of_le'» := P2M_GlobalTheory_DegCnt_InnerIndex_gidx_of_le__68728b2cdd38
