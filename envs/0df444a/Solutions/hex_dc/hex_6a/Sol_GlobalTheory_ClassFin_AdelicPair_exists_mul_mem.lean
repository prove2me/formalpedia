-- Prove2me | solution 1 for GlobalTheory.ClassFin.AdelicPair.exists_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:19:13.038621+00:00
-- url     : https://prove2.me/submissions/83c63158-8254-4734-96a4-84535dd40a62

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_95.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsFiniteAdeleLikePairElementary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
namespace GlobalTheory.ClassFin
namespace AdelicPair
theorem _root_.solution {R : Type} [CommRing R] [Algebra ℚ R] {R₀ : Subring R}
    (h : AdelicPair R R₀) (r : R) : ∃ M : ℕ, 0 < M ∧ (M : R) * r ∈ R₀ := by
  obtain ⟨q, a, ha, e⟩ := h.approx 1 one_pos r
  refine ⟨q.den, q.den_pos, ?_⟩
  have h1 : (q.den : R) * algebraMap ℚ R q = (q.num : R) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_intCast (algebraMap ℚ R)]
    congr 1
    exact Rat.den_mul_eq_num q
  rw [e, mul_add, h1]
  exact R₀.add_mem (intCast_mem R₀ _)
    (R₀.mul_mem (natCast_mem R₀ _) (R₀.mul_mem (natCast_mem R₀ _) ha))
end AdelicPair
end GlobalTheory.ClassFin
