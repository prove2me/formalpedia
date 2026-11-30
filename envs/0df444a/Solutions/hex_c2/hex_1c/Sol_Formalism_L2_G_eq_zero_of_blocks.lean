-- Prove2me | solution 1 for Formalism.L2.G.eq_zero_of_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:21:24.827709+00:00
-- url     : https://prove2.me/submissions/9e11b501-ad1c-4a5c-81b3-4d26c45d3596

import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Theorems.hex_45.hex_95.Thm_Formalism_L2_G_eval_genDet
import Theorems.hex_11.hex_ca.Thm_Formalism_L2_G_genDet_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix MvPolynomial
open scoped TensorProduct
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
namespace Formalism.L2.G
theorem _root_.solution (Q : XR P ℂ)
    (h : ∀ z : ∀ v, Fin (P.n' v) → Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ, (∀ v s, IsUnit (z v s).det) →
      eval (fun x : Var P => z x.1 x.2.1 x.2.2.1 x.2.2.2) Q = 0) : Q = 0 := by
  have h0 : Q * genDet P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero, eval_genDet]
    by_cases hx : ∀ v (s : Fin (P.n' v)), IsUnit (Matrix.of fun a b => x ⟨v, (s, (a, b))⟩ :
        Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ).det
    · have h1 := h (fun v s => Matrix.of fun a b => x ⟨v, (s, (a, b))⟩) hx
      have h2 : (fun y : Var P => (fun v (s : Fin (P.n' v)) => (Matrix.of fun a b => x ⟨v, (s, (a, b))⟩ :
          Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ)) y.1 y.2.1 y.2.2.1 y.2.2.2) = x := by
        funext y
        rfl
      rw [h2] at h1
      rw [h1, zero_mul]
    · push Not at hx
      obtain ⟨v, s, hvs⟩ := hx
      have h3 : (Matrix.of fun a b => x ⟨v, (s, (a, b))⟩ : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ).det = 0 := by
        by_contra hne
        exact hvs (isUnit_iff_ne_zero.2 hne)
      have h4 : (∏ v, ∏ s : Fin (P.n' v), (Matrix.of fun a b => x ⟨v, (s, (a, b))⟩ :
          Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ).det) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) (Finset.prod_eq_zero (Finset.mem_univ s) h3)
      rw [h4, mul_zero]
  exact (mul_eq_zero.1 h0).resolve_right (genDet_ne_zero P)
end Formalism.L2.G
