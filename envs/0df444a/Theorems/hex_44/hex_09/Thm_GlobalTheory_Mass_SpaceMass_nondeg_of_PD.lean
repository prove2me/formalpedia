-- Prove2me | Theorems.hex_44.hex_09.Thm_GlobalTheory_Mass_SpaceMass_nondeg_of_PD
-- name    : GlobalTheory.Mass.SpaceMass.nondeg_of_PD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:55:27.700835+00:00
-- url     : https://prove2.me/theorems/44093899-b16d-5eba-8972-5862a13c7328
-- title:
--   Space Mass: nondeg of PD
-- statement:
--   The Space Mass construction uses the nondeg of PD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MassIntegralLatticesDiscriminantOrderLe.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MassIntegralLatticesDiscriminantOrderLe.lean#L18-L29

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_20.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMassStatement
import Definitions.hex_7d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodulaStatement
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardSublatticesOfIndexLeStatement
import Definitions.hex_7a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMaximalIntegralHermitianLatticeOrthonormalStatement
import Definitions.hex_95.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemGenusIffMaximalIntegralHermitianLatticeStatement
import Definitions.hex_79.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalLatticeLocalFactorProductPosAndLeStatement
import Definitions.hex_6b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassEqWeightedSumFibresStatement
import Definitions.hex_a1.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumMonoSubadditiveStatement
import Definitions.hex_9f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassIntegralLatticesDiscriminantOrderLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.SpaceMass

theorem GlobalTheory.Mass.SpaceMass.nondeg_of_PD {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
    (h : V →ₗ⋆[K] V →ₗ[K] K) (hp : PD h) : h.Nondegenerate := by sorry
