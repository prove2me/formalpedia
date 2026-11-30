-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_isWH_of_eigen_5b57a1d940ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:10:43.143808+00:00
-- url     : https://prove2.me/submissions/efb411a1-6b53-4c14-a63c-dcf61e294e03

import Definitions.hex_d6.hex_c3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevD
import Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
import Theorems.hex_39.hex_b8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_coeff_aeval_scale_856f22d3a4d1
import Theorems.hex_dc.hex_17.Thm_P2M_Formalism_BasicNotions_Examples__NZ_subst_Gtor_3322a410ac23
import Theorems.hex_4d.hex_54.Thm_P2M_Formalism_BasicNotions_Examples__NZ_prod_tor_ef0e9ff73653
import Theorems.hex_05.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_two_inv_pow_inj_12db2392a80f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (e E : P.Xsp) (hE0 : E ≠ 0) (hE : IsWeightedHomogeneous (om P) E (LamTot P))
    (t : Fin P.nV → Fin (P.m + 1) → Kf)
    (he : ∀ v0 a0, P.subst (Gtor P v0 a0) e = t v0 a0 • e) (hEt : ∀ v0 a0, P.subst (Gtor P v0 a0) E = t v0 a0 • E) :
    IsWeightedHomogeneous (om P) e (LamTot P) := by
  obtain ⟨mE, hmE⟩ := ne_zero_iff.mp hE0
  intro m hm
  funext y
  obtain ⟨v0, a0⟩ := y
  have h1 := congrArg (coeff m) (he v0 a0)
  have h2 := congrArg (coeff mE) (hEt v0 a0)
  rw [subst_Gtor, coeff_aeval_scale, prod_tor, coeff_smul, smul_eq_mul] at h1 h2
  have h3 : (2 : Kf)⁻¹ ^ (Finsupp.weight (om P) m (v0, a0)) = t v0 a0 := mul_right_cancel₀ hm h1
  have h4 : (2 : Kf)⁻¹ ^ (Finsupp.weight (om P) mE (v0, a0)) = t v0 a0 := mul_right_cancel₀ hmE h2
  rw [two_inv_pow_inj (h3.trans h4.symm), hE hmE]
end Formalism.BasicNotions.Examples₂.NZ
