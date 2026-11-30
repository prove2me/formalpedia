-- Prove2me | Theorems.hex_46.hex_ae.Thm_GlobalTheory_PlaceConjQ_eq_of_prime_mem
-- name    : GlobalTheory.PlaceConjQ.eq_of_prime_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:04.56713+00:00
-- url     : https://prove2.me/theorems/46aebb71-4a10-50b4-a7ec-37d97d6ebca8
-- title:
--   Place Conj Q: eq of prime mem
-- statement:
--   The Place Conj Q construction uses the eq of prime mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemIneSmulIff.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemIneSmulIff.lean#L9-L23

import Mathlib
import Definitions.hex_a2.hex_07.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_StrictlyAntitoneWeights_HatTripleRepresentations_GradedDegreeZeroLocal
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_7c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemIneSmulIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Pointwise
open GlobalTheory GlobalTheory.PlaceConjQ

theorem GlobalTheory.PlaceConjQ.eq_of_prime_mem {q : ℕ} (hq : q.Prime) {v w : HeightOneSpectrum (𝓞 ℚ)}
    (hv : ((q : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) (hw : ((q : ℕ) : 𝓞 ℚ) ∈ w.asIdeal) : v = w := by sorry
