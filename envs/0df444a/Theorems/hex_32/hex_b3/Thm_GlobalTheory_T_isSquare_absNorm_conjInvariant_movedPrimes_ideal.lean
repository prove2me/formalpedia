-- Prove2me | Theorems.hex_32.hex_b3.Thm_GlobalTheory_T_isSquare_absNorm_conjInvariant_movedPrimes_ideal
-- name    : GlobalTheory.T.isSquare_absNorm_conjInvariant_movedPrimes_ideal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:41:01.595889+00:00
-- url     : https://prove2.me/theorems/32b3c36a-3939-56ac-8194-9f094c670418
-- title:
--   T: is Square abs Norm conj Invariant moved Primes ideal
-- statement:
--   The T construction uses the is Square abs Norm conj Invariant moved Primes ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSquareAbsNormConjInvariantMovedPrimesIdealStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSquareAbsNormConjInvariantMovedPrimesIdealStatement.lean#L6-L7

import Mathlib
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSquareAbsNormConjInvariantMovedPrimesIdeal
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSquareAbsNormConjInvariantMovedPrimesIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isSquare_absNorm_conjInvariant_movedPrimes_ideal : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (𝔡 : Ideal (𝓞 E)), 𝔡 ≠ ⊥ → 𝔡.map (H.bar : 𝓞 E →+* 𝓞 E) = 𝔡 → (∀ P : Ideal (𝓞 E), P.IsPrime → 𝔡 ≤ P → P.map (H.bar : 𝓞 E →+* 𝓞 E) ≠ P) → IsSquare (Ideal.absNorm 𝔡) := by sorry
