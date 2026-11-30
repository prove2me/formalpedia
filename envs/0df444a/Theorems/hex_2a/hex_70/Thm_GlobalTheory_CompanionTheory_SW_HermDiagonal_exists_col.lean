-- Prove2me | Theorems.hex_2a.hex_70.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_exists_col
-- name    : GlobalTheory.CompanionTheory.SW.HermDiagonal.exists_col
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:14:21.93483+00:00
-- url     : https://prove2.me/theorems/2a702a20-1fdd-5bbb-878a-70f97f83a5c6
-- title:
--   Herm Diagonal: exists col
-- statement:
--   The Herm Diagonal construction uses the exists col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HermitianDiagonalizeOverReducedTensor.lean#L65-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HermitianDiagonalizeOverReducedTensor.lean#L65-L94

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_b7.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_QuadFiniteDimensional
import Definitions.hex_75.hex_94.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianDiagonalizeOverReducedTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermDiagonal
open HeckeCharacterZeroLocus.SiegelWeilU Matrix
open scoped TensorProduct
variable {B : Type} [CommRing B]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.SW.HermDiagonal.exists_col [Finite (MaximalSpectrum B)] (i0 : ι) (x l : ι → B)
    (h : ∑ i, l i * x i = 1) : ∃ g : Matrix ι ι B, IsUnit g.det ∧ ∀ i, g i i0 = x i := by sorry
