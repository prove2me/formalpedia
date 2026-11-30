-- Prove2me | solution 1 for GlobalTheory.T.exists_intPoly_esymm_eq_powerSum_multiset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:24:24.678254+00:00
-- url     : https://prove2.me/submissions/657dc1f2-e9f2-4d30-8bbc-51699ad6aeea

import Mathlib
import Definitions.hex_ed.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntPolyEsymmEqPowerSumMultiset
import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_ba.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntPolyEsymmEqPowerSumMultisetStatement
import Theorems.hex_d8.hex_d6.Thm_GlobalTheory_PowerSumPoly_exists_intPoly_psum_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ a n : ℕ, 1 ≤ n → ∃ P : MvPolynomial (Fin (a + 1)) ℤ, ∀ s : Multiset ℂ, Multiset.card s = a → MvPolynomial.aeval (fun j : Fin (a + 1) => s.esymm j) P = (s.map (· ^ n)).sum := by
  first | exact @GlobalTheory.PowerSumPoly.exists_intPoly_psum_eq | exact GlobalTheory.PowerSumPoly.exists_intPoly_psum_eq | (intros; apply GlobalTheory.PowerSumPoly.exists_intPoly_psum_eq <;> assumption)
end _root_.GlobalTheory.T
