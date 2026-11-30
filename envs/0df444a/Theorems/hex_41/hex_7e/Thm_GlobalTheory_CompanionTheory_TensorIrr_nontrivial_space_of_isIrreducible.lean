-- Prove2me | Theorems.hex_41.hex_7e.Thm_GlobalTheory_CompanionTheory_TensorIrr_nontrivial_space_of_isIrreducible
-- name    : GlobalTheory.CompanionTheory.TensorIrr.nontrivial_space_of_isIrreducible
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:32:19.491954+00:00
-- url     : https://prove2.me/theorems/417ebe9a-1d43-5006-b30f-33e21b348c14
-- title:
--   Tensor Irr: nontrivial space of is Irreducible
-- statement:
--   The Tensor Irr construction uses the nontrivial space of is Irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PiTensorIrreducibleNontrivial.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PiTensorIrreducibleNontrivial.lean#L9-L14

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_95.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiTensorIrreducibleNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensorIrr

theorem GlobalTheory.CompanionTheory.TensorIrr.nontrivial_space_of_isIrreducible {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (h : ρ.IsIrreducible) : Nontrivial V := by sorry
