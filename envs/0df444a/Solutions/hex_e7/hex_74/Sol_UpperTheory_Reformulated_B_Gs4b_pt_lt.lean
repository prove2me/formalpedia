-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Gs4b.pt_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:57:54.52442+00:00
-- url     : https://prove2.me/submissions/8558aa2c-3bb4-4e9b-9427-050ac98c29d7

import Mathlib
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
import Definitions.hex_0f.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PtLt
import Theorems.hex_cc.hex_a4.Thm_UpperTheory_Reformulated_B_NormLtOne_norm_lt_one
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Gs4b
theorem _root_.solution :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] {c : UpperTheory.V.HV.Coef l} {R : Type} [inst_1 : CommRing R]
      [inst_2 : Algebra (↥c.O) R] [inst_3 : IsLocalRing R] (y : R →ₐ[↥c.O] Formalism.ConjugateSelfDual.Qbar l),
      ∀ a ∈ IsLocalRing.maximalIdeal R, ‖(y : R → Formalism.ConjugateSelfDual.Qbar l) a‖ < (1 : ℝ) := by
  intro l _ c R _ _ _ y a ha
  exact UpperTheory.Reformulated.B.NormLtOne.norm_lt_one (l := l) (O := ↥c.O) y a ha
end UpperTheory.Reformulated.B.Gs4b
