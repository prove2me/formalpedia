-- Prove2me | Theorems.hex_10.hex_d4.Thm_GlobalTheory_Ker_LevelMove_nsmul_mem_tens
-- name    : GlobalTheory.Ker.LevelMove.nsmul_mem_tens
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:25:31.163594+00:00
-- url     : https://prove2.me/theorems/10d4a9b1-ca43-5484-a8bf-050c58131308
-- title:
--   Level Move: nsmul mem tens
-- statement:
--   The Level Move construction uses the nsmul mem tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/WeilPairLevelTrivialMapsLevelVector.lean#L54-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/WeilPairLevelTrivialMapsLevelVector.lean#L54-L66

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_55.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUniqueStatement
import Definitions.hex_6a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelTestFunctionMapLinearInjectiveEquivarStatement
import Definitions.hex_a2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLawsStatement
import Definitions.hex_db.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevelStatement
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransportStatement
import Definitions.hex_1e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FinitePointsCarryLatticeVacuumToMovedVacuumStatement
import Definitions.hex_62.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DefiniteGroupVacuumPhaseIndependentOfLatticeStatement
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RowsCongrOfTrivialAtLevelStatement
import Definitions.hex_7b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilPairLevelTrivialMapsLevelVector
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.LevelMove
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

theorem GlobalTheory.Ker.LevelMove.nsmul_mem_tens {n : ℕ} {Λ : Lt E n} {L : Lt E r} {𝔠 𝔪 : Ideal (𝓞 E)} {M : ℕ} (hM : (M : 𝓞 E) ∈ 𝔪)
    {y : Matrix (Fin n) (Fin r) E} (hy : y ∈ tens Λ (𝔠 • L)) : M • y ∈ tens Λ (𝔪 • L) := by sorry
