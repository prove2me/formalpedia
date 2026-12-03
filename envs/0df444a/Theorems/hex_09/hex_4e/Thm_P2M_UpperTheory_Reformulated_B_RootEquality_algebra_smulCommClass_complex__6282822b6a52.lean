-- Prove2me | Theorems.hex_09.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_RootEquality_algebra_smulCommClass_complex__6282822b6a52
-- name    : P2M_UpperTheory_Reformulated_B_RootEquality_algebra_smulCommClass_complex__6282822b6a52
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T21:31:21.131153+00:00
-- url     : https://prove2.me/theorems/094e223c-8e87-5e01-b4b8-4eb041e8bfe0
-- title:
--   P2 M Upper Theory Reformulated B Root Equality algebra smul Comm Class complex  6282822b6a52: P2 M Upper Theory Reformulated B Root Equality algebra smul Comm Class complex  6282822b6a52
-- statement:
--   The P2 M Upper Theory Reformulated B Root Equality algebra smul Comm Class complex  6282822b6a52 construction uses the P2 M Upper Theory Reformulated B Root Equality algebra smul Comm Class complex  6282822b6a52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RootEquality.lean#L1405-L1438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RootEquality.lean#L1405-L1438

import Mathlib
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_9d.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryCriterion
import Definitions.hex_4a.hex_f9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RootEquality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_RootEquality_algebra_smulCommClass_complex__6282822b6a52.{u_1, u_2} :
    ∀ {F : Type u_1} {Ω : Type u_2} [inst : Field F] [@NumberField F inst] [inst_2 : Field Ω]
      [inst_3 :
        @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))]
      (A : @ValuationSubring Ω inst_2) {σ : @UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3},
      @Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) (Set (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
          (@Set.instMembership (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
          (@UpperTheory.Reformulated.B.RootEquality.Inertia F Ω inst inst_2 inst_3 A) σ →
        @Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) (Set (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
          (@Set.instMembership (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))

          (@UpperTheory.Reformulated.B.RootEquality.Inertia F Ω inst inst_2 inst_3 A)
          (@Inv.inv (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
            (@InvOneClass.toInv (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
              (@DivInvOneMonoid.toInvOneClass (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                (@DivisionMonoid.toDivInvOneMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@Group.toDivisionMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3)))))
            σ) := by sorry

alias «UpperTheory».«Reformulated».«B».«RootEquality».«algebra_smulCommClass_complex».«» := P2M_UpperTheory_Reformulated_B_RootEquality_algebra_smulCommClass_complex__6282822b6a52
