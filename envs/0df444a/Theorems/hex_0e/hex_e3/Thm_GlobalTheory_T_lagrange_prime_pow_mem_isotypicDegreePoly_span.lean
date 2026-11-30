-- Prove2me | Theorems.hex_0e.hex_e3.Thm_GlobalTheory_T_lagrange_prime_pow_mem_isotypicDegreePoly_span
-- name    : GlobalTheory.T.lagrange_prime_pow_mem_isotypicDegreePoly_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:55:14.679053+00:00
-- url     : https://prove2.me/theorems/0ee3ec68-26c8-5493-a110-41fa73ca6ace
-- title:
--   T: lagrange prime pow mem isotypic Degree Poly span
-- statement:
--   The T construction uses the lagrange prime pow mem isotypic Degree Poly span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LagrangePrimePowMemIsotypicDegreePolySpanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LagrangePrimePowMemIsotypicDegreePolySpanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_48.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LagrangePrimePowMemIsotypicDegreePolySpan
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
import Definitions.hex_1e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LagrangePrimePowMemIsotypicDegreePolySpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lagrange_prime_pow_mem_isotypicDegreePoly_span : ∀ (l e a : ℕ) [Fact l.Prime], 1 ≤ a → e + 1 = l ^ a → ∀ (Sig : Finset (ZMod e)) (c : ZMod e) (A' N : ℕ), Sig.card ≤ N → 2 * A' + 2 < l → ∃ α β : Polynomial ℤ_[l], Polynomial.C ((l : ℤ_[l]) ^ GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds.rho l Sig N) = α * (GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds.P₁ Sig c A').map (Int.castRingHom ℤ_[l]) + β * (GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds.P₂ Sig c A').map (Int.castRingHom ℤ_[l]) := by sorry
