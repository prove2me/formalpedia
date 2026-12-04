-- Prove2me | Theorems.hex_1f.hex_41.Thm_GlobalTheory_CompanionTheory_GunrVol_fv_sc
-- name    : GlobalTheory.CompanionTheory.GunrVol.fv_sc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:56:07.501409+00:00
-- url     : https://prove2.me/theorems/1f416448-6775-5de0-a08b-cbf2f4ab60fd
-- title:
--   Gunr Vol: fv sc
-- statement:
--   The Gunr Vol construction uses the fv sc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeVolumeUnramified.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeVolumeUnramified.lean#L31-L35

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_c3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SelfDualVol
import Definitions.hex_04.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrVol
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct
open PositivityTheory.SiegelWeilFormula.Gunr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] finFE
attribute [local instance] isModTopA
attribute [local instance] isTopRingA

theorem GlobalTheory.CompanionTheory.GunrVol.fv_sc (v : HeightOneSpectrum (𝓞 F)) : SecondCountableTopology (Fv F v) := by sorry
