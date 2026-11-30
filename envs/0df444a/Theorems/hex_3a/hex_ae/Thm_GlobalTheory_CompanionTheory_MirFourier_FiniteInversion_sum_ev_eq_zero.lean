-- Prove2me | Theorems.hex_3a.hex_ae.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_sum_ev_eq_zero
-- name    : GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.sum_ev_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:44:12.179684+00:00
-- url     : https://prove2.me/theorems/3aaee883-c816-51e7-bfde-547b212317c6
-- title:
--   Finite Inversion: sum ev eq zero
-- statement:
--   The Finite Inversion construction uses the sum ev eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean#L114-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean#L114-L139

import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_de.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelOfSmallBoxCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.MirFourier.FiniteInversion
open GlobalTheory.CompanionTheory.TwistedAverage
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle}
variable (ψ)

theorem GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.sum_ev_eq_zero {n : ℕ} (S T : Subgroup (Multiplicative (Fin n → k)))
    [Fintype (S ⧸ T.subgroupOf S)] (x : Multiplicative (Fin n → k))
    (hT : ∀ t ∈ T, chi k ψ (Multiplicative.toAdd t) x = 1)
    {l : Multiplicative (Fin n → k)} (hl : l ∈ S) (hne : chi k ψ l.toAdd x ≠ 1) :
    ∑ q : S ⧸ T.subgroupOf S, ev ψ x (q.out : Multiplicative (Fin n → k)) = 0 := by sorry
