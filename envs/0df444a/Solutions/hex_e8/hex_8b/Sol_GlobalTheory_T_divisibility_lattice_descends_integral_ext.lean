-- Prove2me | solution 1 for GlobalTheory.T.divisibility_lattice_descends_integral_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:58:56.643524+00:00
-- url     : https://prove2.me/submissions/a3bc8eaf-435b-4828-b8b9-e63394a7a224

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExt
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExtStatement
import Theorems.hex_21.hex_4e.Thm_GlobalTheory_RingChain_dvd_descends_of_isIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A' B : Type) [CommRing A'] [IsDomain A'] [IsIntegrallyClosed A'] [CommRing B] [IsDomain B] (g : A' →+* B), Function.Injective g → g.IsIntegral → (∀ a x : A', a ≠ 0 → g a ∣ g x → a ∣ x) ∧ ∀ (h : ℕ) (a : A'), a ≠ 0 → ∀ x : Fin h → A', piMap g (Fin h) x ∈ baseOf (g a) h ↔ x ∈ baseOf a h := by
  first | exact @GlobalTheory.RingChain.dvd_descends_of_isIntegral | exact GlobalTheory.RingChain.dvd_descends_of_isIntegral | (intros; apply GlobalTheory.RingChain.dvd_descends_of_isIntegral <;> assumption)
end _root_.GlobalTheory.T
