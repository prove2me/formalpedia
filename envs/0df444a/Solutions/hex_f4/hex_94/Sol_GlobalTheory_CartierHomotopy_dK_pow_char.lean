-- Prove2me | solution 1 for GlobalTheory.CartierHomotopy.dK_pow_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:53.663852+00:00
-- url     : https://prove2.me/submissions/e0765bdb-aa96-46da-88cc-440ce3f87ccb

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_49.hex_ab.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_EulerContractionCartanFormula
import Definitions.hex_ed.hex_c4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierProjectionPthPower
import Definitions.hex_b1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCoordinateWedgeLinearIndependentSpanEqTopStatement
import Definitions.hex_97.hex_4f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierProjectionProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.CartierHomotopy
variable {K : Type} [Field K]
namespace GlobalTheory.CartierHomotopy
theorem _root_.solution (p : ℕ) [CharP K p] (g : K) : dK (g ^ p) = 0 := by
  unfold dK
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
end GlobalTheory.CartierHomotopy
