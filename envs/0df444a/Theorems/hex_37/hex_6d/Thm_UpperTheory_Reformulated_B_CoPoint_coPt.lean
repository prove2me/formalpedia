-- Prove2me | Theorems.hex_37.hex_6d.Thm_UpperTheory_Reformulated_B_CoPoint_coPt
-- name    : UpperTheory.Reformulated.B.CoPoint.coPt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:42:51.581965+00:00
-- url     : https://prove2.me/theorems/376d4c7c-b40a-5456-9793-ca3941ad5977
-- title:
--   Co Point: co Pt
-- statement:
--   The Co Point construction uses the co Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CoPoint.lean#L12-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CoPoint.lean#L12-L63

import Mathlib
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Definitions.hex_d9.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LeAdicClosure
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_ed.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FiniteResidue
import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_64.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsUnitOfInvIntegral
import Definitions.hex_b6.hex_a5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ResidueHomNorm
import Definitions.hex_06.hex_31.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FiniteOfIsFiniteLength
import Definitions.hex_b9.hex_ab.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DigitExpansionLattice
import Definitions.hex_11.hex_3a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoPoint
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.CoPoint.coPt :
    ∀ (l : ℕ) [inst : Fact (Nat.Prime l)] (c : UpperTheory.V.HV.Coef l) [UpperTheory.V.Fr.IsCoef l ↥c.O] (R : Type)
    [inst_2 : CommRing R] [inst_3 : Algebra (↥c.O) R] [inst_4 : UpperTheory.V.Alg.IsCO (↥c.O) R]
    (y : R →ₐ[↥c.O] Formalism.ConjugateSelfDual.Qbar l),
    Module.Finite ↥c.O ↥y.range ∧
      (∀ (a : R), ‖(y : R → Formalism.ConjugateSelfDual.Qbar l) a‖ ≤ (1 : ℝ)) ∧
        ∀ a ∈ IsLocalRing.maximalIdeal R,
          ‖(y : R → Formalism.ConjugateSelfDual.Qbar l) a‖ <
            (1 :
              ℝ) := by sorry
