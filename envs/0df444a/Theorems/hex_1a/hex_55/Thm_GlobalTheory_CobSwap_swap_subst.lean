-- Prove2me | Theorems.hex_1a.hex_55.Thm_GlobalTheory_CobSwap_swap_subst
-- name    : GlobalTheory.CobSwap.swap_subst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:13:19.870057+00:00
-- url     : https://prove2.me/theorems/1a55bba6-4052-5efc-aa0d-5019aea8803f
-- title:
--   Cob Swap: swap subst
-- statement:
--   The Cob Swap construction uses the swap subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapVariableGroupsFormalGroupLawCoboundaryOneCom.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapVariableGroupsFormalGroupLawCoboundaryOneCom.lean#L19-L23

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_19.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapVariableGroupsFormalGroupLawCoboundaryOneCom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.CobSwap

theorem GlobalTheory.CobSwap.swap_subst {R : Type} [CommRing R] {d : ℕ} (ν : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (hν : ∀ i, constantCoeff (ν i) = 0) (f : MvPowerSeries (Fin d) R) :
    swap (subst ν f) = subst (fun i => swap (ν i)) f := by sorry
