-- Prove2me | Theorems.hex_02.hex_8a.Thm_GlobalTheory_CompanionTheory_TensorIrr_nontrivial_piTensorProduct_of_nontrivial
-- name    : GlobalTheory.CompanionTheory.TensorIrr.nontrivial_piTensorProduct_of_nontrivial
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:32:29.742574+00:00
-- url     : https://prove2.me/theorems/028a9669-889f-56ff-b8d1-cddd71e468ec
-- title:
--   Tensor Irr: nontrivial pi Tensor Product of nontrivial
-- statement:
--   The Tensor Irr construction uses the nontrivial pi Tensor Product of nontrivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PiTensorIrreducibleNontrivial.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PiTensorIrreducibleNontrivial.lean#L16-L31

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

theorem GlobalTheory.CompanionTheory.TensorIrr.nontrivial_piTensorProduct_of_nontrivial {ι : Type} [Fintype ι] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Nontrivial (V i)] :
    Nontrivial (PiTensorProduct ℂ V) := by sorry
