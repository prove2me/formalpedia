-- Prove2me | Theorems.hex_12.hex_ce.Thm_GlobalTheory_CompanionTheory_Rodier_Bad_isClopen_supp
-- name    : GlobalTheory.CompanionTheory.Rodier.Bad.isClopen_supp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:05:43.968483+00:00
-- url     : https://prove2.me/theorems/12ce292a-b9cc-50c5-8e9a-e576fde026e9
-- title:
--   Bad: is Clopen supp
-- statement:
--   The Bad construction uses the is Clopen supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionOpenCellModuloWhittaker.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionOpenCellModuloWhittaker.lean#L27-L37

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_c9.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenExhaustionStabilizes
import Definitions.hex_29.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedUnipotentCompactExhaustion
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_ae.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatCellHeightStratification
import Definitions.hex_07.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentDescentOrOpenCell
import Definitions.hex_a3.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCharacterNontrivialOnCell
import Definitions.hex_c8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellHeightLocalReduction
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_b0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasCompactSupportDescend
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionOpenCellModuloWhittaker
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.Bad
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup W] [Module ℂ W]
  {P : Subgroup G} {τ : Representation ℂ P W}

theorem GlobalTheory.CompanionTheory.Rodier.Bad.isClopen_supp (f : smoothPart (ind P τ)) : IsClopen {g | f.1.1 g ≠ 0} := by sorry
