-- Prove2me | Theorems.hex_05.hex_e2.Thm_GlobalTheory_T_completion_normal_of_unramified
-- name    : GlobalTheory.T.completion_normal_of_unramified
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:26:40.144481+00:00
-- url     : https://prove2.me/theorems/05e2128c-a760-5d28-ac47-14b1e63e742d
-- title:
--   T: completion normal of unramified
-- statement:
--   The T construction uses the completion normal of unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompletionNormalOfUnramifiedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompletionNormalOfUnramifiedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionNormalOfUnramified
import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ab.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionNormalOfUnramifiedStatement
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.completion_normal_of_unramified : ∀ (D T : Type) [CommRing D] [IsDomain D] [IsLocalRing D] [IsIntegrallyClosed D] [CharZero D] [Algebra.EssFiniteType ℤ D] [CommRing T] [IsLocalRing T] (h : D →+* T), IsNoetherianRing T → IsLocalHom h → h.Flat → (maximalIdeal D).map h = maximalIdeal T → ((residue T).comp h).Finite → ((residue T).comp h).FormallyUnramified → IsDomain (AdicCompletion (maximalIdeal T) T) ∧ IsIntegrallyClosed (AdicCompletion (maximalIdeal T) T) := by sorry
