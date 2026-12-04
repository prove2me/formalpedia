-- Prove2me | Theorems.hex_30.hex_1c.Thm_P2M_GlobalTheory_CompanionTheory_AvgFree_HD_map_char__1851055da127
-- name    : P2M_GlobalTheory_CompanionTheory_AvgFree_HD_map_char__1851055da127
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:04:32.949289+00:00
-- url     : https://prove2.me/theorems/301c3350-7be7-505c-80eb-594d5d59d904
-- title:
--   P2 M Global Theory Companion Theory Avg Free HD map char  1851055da127: P2 M Global Theory Companion Theory Avg Free HD map char  1851055da127
-- statement:
--   The P2 M Global Theory Companion Theory Avg Free HD map char  1851055da127 construction uses the P2 M Global Theory Companion Theory Avg Free HD map char  1851055da127 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnit.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnit.lean#L19-L23

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
import Definitions.hex_3d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingMeasureByUnit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.HD
open PI.IwaMeasEx.MH GlobalTheory.CompanionTheory.SW
variable {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
  [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

theorem P2M_GlobalTheory_CompanionTheory_AvgFree_HD_map_char__1851055da127 (μ : Measure A) [μ.IsAddHaarMeasure] (φ : A ≃ₜ+ A) :
    μ.map φ = (addEquivAddHaarChar φ)⁻¹ • μ := by sorry

alias «GlobalTheory».«CompanionTheory».«AvgFree».«HD».«map_char'» := P2M_GlobalTheory_CompanionTheory_AvgFree_HD_map_char__1851055da127
