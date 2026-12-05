-- Prove2me | Theorems.hex_1a.hex_2d.Thm_GlobalTheory_CompanionTheory_GoodHerm_volume_integral_hermitian_one
-- name    : GlobalTheory.CompanionTheory.GoodHerm.volume_integral_hermitian_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:09:05.910636+00:00
-- url     : https://prove2.me/theorems/1a2df664-22db-5b0e-aa48-bb0c5adc9a4d
-- title:
--   Good Herm: volume integral hermitian one
-- statement:
--   The Good Herm construction uses the volume integral hermitian one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralHermitianVolumeOne.lean#L322-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralHermitianVolumeOne.lean#L322-L330

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_22.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralHermitianVolumeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GoodHerm
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.SiegelWeilFormula.Gunr PositivityTheory.PfSWUS.Loc Topology
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.GoodHerm.volume_integral_hermitian_one : HermitianLatticeVolumeOne := by sorry
