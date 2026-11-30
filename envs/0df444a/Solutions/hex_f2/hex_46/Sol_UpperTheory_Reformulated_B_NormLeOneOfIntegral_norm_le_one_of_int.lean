-- Prove2me | solution 1 for UpperTheory.Reformulated.B.NormLeOneOfIntegral.norm_le_one_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:35:13.435057+00:00
-- url     : https://prove2.me/submissions/a4d61888-013b-4762-9a39-8dff4383c979

import Mathlib
import Definitions.hex_f3.hex_5b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.NormLeOneOfIntegral
theorem _root_.solution :
    ∀ {A K : Type} [inst : CommRing A]
    [inst_1 : NormedField K] [IsUltrametricDist K] [inst_3 : Algebra A K],
    (∀ (a : A), ‖(Algebra.algebraMap A K : A → K) a‖ ≤ (1 : ℝ)) → ∀ {x : K}, IsIntegral A x → ‖x‖ ≤ (1 : ℝ) := by
  intro A K _ _ _ _ h x hx
  let v : Valuation K NNReal := NormedField.valuation
  have hv : ∀ y : K, v y ≤ 1 ↔ ‖y‖ ≤ 1 := fun y => by
    change ‖y‖₊ ≤ 1 ↔ ‖y‖ ≤ 1
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
  let f : A →+* v.integer :=
    (algebraMap A K).codRestrict v.integer (fun a => (hv _).2 (h a))
  have hx' : IsIntegral v.integer x :=
    IsIntegral.map_of_comp_eq f (RingHom.id K) (by ext a; rfl) hx
  exact (hv x).1 ((Valuation.integer.integers v).mem_of_integral hx')
end UpperTheory.Reformulated.B.NormLeOneOfIntegral
