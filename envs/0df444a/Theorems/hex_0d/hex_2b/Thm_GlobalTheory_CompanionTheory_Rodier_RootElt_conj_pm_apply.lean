-- Prove2me | Theorems.hex_0d.hex_2b.Thm_GlobalTheory_CompanionTheory_Rodier_RootElt_conj_pm_apply
-- name    : GlobalTheory.CompanionTheory.Rodier.RootElt.conj_pm_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:36:10.146585+00:00
-- url     : https://prove2.me/theorems/0d2b7a9b-5391-555e-956c-376513aedb68
-- title:
--   Root Elt: conj pm apply
-- statement:
--   The Root Elt construction uses the conj pm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCharacterNontrivialOnCell.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCharacterNontrivialOnCell.lean#L26-L29

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_a3.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCharacterNontrivialOnCell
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.RootElt

theorem GlobalTheory.CompanionTheory.Rodier.RootElt.conj_pm_apply {k : Type} [Field k] {N : ℕ} (w : Equiv.Perm (Fin N)) (g : GL (Fin N) k) (a b : Fin N) :
    (GroundTheory.Automorphic.permGL k w * g * (GroundTheory.Automorphic.permGL k w)⁻¹).val a b = g.val (w⁻¹ a) (w⁻¹ b) := by sorry
