-- Prove2me | Theorems.hex_43.hex_4d.Thm_GlobalTheory_CompanionTheory_SatakeBound_orthogonality_of_lattice_character
-- name    : GlobalTheory.CompanionTheory.SatakeBound.orthogonality_of_lattice_character
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:51:35.824637+00:00
-- url     : https://prove2.me/theorems/434d2a37-454f-5214-9dc5-0a504683b2a4
-- title:
--   Satake Bound: orthogonality of lattice character
-- statement:
--   The Satake Bound construction uses the orthogonality of lattice character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalityOfLatticeCharacter.lean#L47-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalityOfLatticeCharacter.lean#L47-L95

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalityOfLatticeCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.JacquetShalikaLocal
open MeasureTheory ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.SatakeBound.orthogonality_of_lattice_character : L0 → L1 := by sorry
