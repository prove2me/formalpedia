-- Prove2me | Theorems.hex_1e.hex_c0.Thm_GlobalTheory_CompleteNakayamaLocal_finite_of_maximalIdeal_map_eq
-- name    : GlobalTheory.CompleteNakayamaLocal.finite_of_maximalIdeal_map_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:41:27.37583+00:00
-- url     : https://prove2.me/theorems/1ec0ef3f-3c93-47c3-8a1b-9e73514643a1
-- title:
--   Complete Nakayama Local: finite of maximal Ideal map eq
-- statement:
--   The Complete Nakayama Local construction uses the finite of maximal Ideal map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteOfResidueFiniteComplete.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteOfResidueFiniteComplete.lean#L7-L17

import Mathlib
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_62.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOfResidueFiniteComplete
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompleteNakayamaLocal

theorem GlobalTheory.CompleteNakayamaLocal.finite_of_maximalIdeal_map_eq : ∀ {B R : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [CommRing R] [IsLocalRing R] (ψ : B →+* R), IsAdicComplete (maximalIdeal B) B → IsAdicComplete (maximalIdeal R) R → (maximalIdeal B).map ψ = maximalIdeal R → ((residue R).comp ψ).Finite → ψ.Finite := by sorry
