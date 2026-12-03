-- Prove2me | Theorems.hex_33.hex_ce.Thm_GlobalTheory_LKBound_integral_of_term_ne_zero
-- name    : GlobalTheory.LKBound.integral_of_term_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:19:23.662543+00:00
-- url     : https://prove2.me/theorems/33ce1be9-cc1e-524c-996e-972f9f1e907c
-- title:
--   LKBound: integral of term ne zero
-- statement:
--   The LKBound construction uses the integral of term ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedDenominatorsNonzeroTerms.lean#L16-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedDenominatorsNonzeroTerms.lean#L16-L93

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralSmulOfCharpolyCoeffMulIntStatement
import Definitions.hex_1c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHeckeTestFunctionSupportCompactStatement
import Definitions.hex_46.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactConjCharpolyBoundedDenominatorsAwayPStatement
import Definitions.hex_3f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitNormBoundsStatement
import Definitions.hex_41.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClassesStatement
import Definitions.hex_b7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicCoeffDenominatorBoundOfBoundedRootsStatement
import Definitions.hex_55.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenBoundCombinePadicPrimeToPStatement
import Definitions.hex_e7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedDenominatorsNonzeroTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKBound

theorem GlobalTheory.LKBound.integral_of_term_ne_zero : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (L : G.Level) (f : G.GAf → ℂ) (r : ℕ) (K : Subgroup (Gr G r)) (φ : Gr G r → ℂ), IsSimple G → 0 < r → IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f → IsTest (sigG G r) (KHT p G.m G.n r G.Fw) K φ → ∃ N : ℕ, 0 < N ∧ ∀ P : Pair G, (∃ μ, P.Mark μ) → P.term L.K.toSubgroup f r K φ ≠ 0 → IsIntegral ℤ ((N : ℤ) • (P.γ : G.C)) ∧ IsIntegral ℤ ((N : ℤ) • ((P.γ⁻¹ : G.Cˣ) : G.C)) := by sorry
