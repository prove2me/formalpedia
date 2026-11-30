-- Prove2me | Theorems.hex_3e.hex_f9.Thm_GlobalTheory_CompanionTheory_TraceJac_det_completed_eq_minor
-- name    : GlobalTheory.CompanionTheory.TraceJac.det_completed_eq_minor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:15:07.420562+00:00
-- url     : https://prove2.me/theorems/3ef9934d-f9f6-4aba-ba30-849b39926132
-- title:
--   Trace Jac: det completed eq minor
-- statement:
--   The Trace Jac construction uses the det completed eq minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FractionFieldTranscendenceBasisExt.lean#L8-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FractionFieldTranscendenceBasisExt.lean#L8-L34

import Mathlib
import Definitions.hex_f9.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimeDvdNotUnit
import Definitions.hex_51.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FractionFieldTranscendenceBasisExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceJac

theorem GlobalTheory.CompanionTheory.TraceJac.det_completed_eq_minor {L : Type*} [Field L] {d m : ℕ} (κ : Fin m ↪ Fin d)
    (E : Fin d → L → L) (τ : Fin d → L) (hE : ∀ k j, E k (τ j) = if k = j then 1 else 0)
    (β : Fin m → L) :
    let e : Fin m ⊕ ↥(Set.range κ)ᶜ ≃ Fin d :=
      (Equiv.sumCongr (Equiv.ofInjective κ κ.injective) (Equiv.refl _)).trans
        (Equiv.Set.sumCompl (Set.range κ))
    (Matrix.of fun k l => E k ((Sum.elim β (fun j : ↥(Set.range κ)ᶜ => τ j)) (e.symm l))).det =
      (Matrix.of fun k l => E (κ k) (β l)).det := by sorry
