-- Prove2me | Theorems.hex_00.hex_5f.Thm_P2M_UpperTheory_Reformulated_B_RootEquality_aux12__e5c97aa8560b
-- name    : P2M_UpperTheory_Reformulated_B_RootEquality_aux12__e5c97aa8560b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T21:31:21.058044+00:00
-- url     : https://prove2.me/theorems/005ff225-1493-5601-9839-6fc3873eecc0
-- title:
--   P2 M Upper Theory Reformulated B Root Equality aux12  e5c97aa8560b: P2 M Upper Theory Reformulated B Root Equality aux12  e5c97aa8560b
-- statement:
--   The P2 M Upper Theory Reformulated B Root Equality aux12  e5c97aa8560b construction uses the P2 M Upper Theory Reformulated B Root Equality aux12  e5c97aa8560b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RootEquality.lean#L1265-L1403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RootEquality.lean#L1265-L1403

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

theorem P2M_UpperTheory_Reformulated_B_RootEquality_aux12__e5c97aa8560b.{u_1, u_2} :
    ∀ {F : Type u_2} {Ω : Type u_1} [inst : Field F] [inst_1 : Field Ω]
      [inst_2 :
        @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))]
      (A : @ValuationSubring Ω inst_1),
      And
        (@Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
          (@Subgroup
            (@AlgEquiv F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
              (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
              (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2
              inst_2)
            (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
              (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2))
          (@SetLike.instMembership
            (@Subgroup
              (@AlgEquiv F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2
                inst_2)
              (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2))
            (@AlgEquiv F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
              (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
              (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2
              inst_2)
            (@Subgroup.instSetLike
              (@AlgEquiv F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))

                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2
                inst_2)
              (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2)))
          (@ValuationSubring.decompositionSubgroup F Ω inst inst_1 inst_2 A)
          (@OfNat.ofNat (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2) (nat_lit 1)
            (@One.toOfNat1 (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
              (@MulOne.toOne (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                (@MulOneClass.toMulOne (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                  (@Monoid.toMulOneClass (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                    (@DivInvMonoid.toMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                      (@Group.toDivInvMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                        (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                          inst_2)))))))))
        (∀ (x : Ω),
          @LE.le (@ValuationSubring.ValueGroup Ω inst_1 A)
              (@Preorder.toLE (@ValuationSubring.ValueGroup Ω inst_1 A)
                (@PartialOrder.toPreorder (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@SemilatticeInf.toPartialOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@Lattice.toSemilatticeInf (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@DistribLattice.toLattice (@ValuationSubring.ValueGroup Ω inst_1 A)
                        (@instDistribLatticeOfLinearOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                          (@LinearOrderedCommMonoidWithZero.toLinearOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                            (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                              (@ValuationSubring.ValueGroup Ω inst_1 A)
                              (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))))))))
              (@DFunLike.coe
                (@Valuation Ω (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                    (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A))
                  (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1)))
                Ω (fun (x : Ω) ↦ @ValuationSubring.ValueGroup Ω inst_1 A)
                (@Valuation.instFunLike Ω (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1))
                  (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                    (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))
                (@ValuationSubring.valuation Ω inst_1 A) x)
              (@OfNat.ofNat (@ValuationSubring.ValueGroup Ω inst_1 A) (nat_lit 1)
                (@One.toOfNat1 (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@InvOneClass.toOne (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@DivInvOneMonoid.toInvOneClass (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@DivisionMonoid.toDivInvOneMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                        (@DivisionCommMonoid.toDivisionMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                          (@CommGroupWithZero.toDivisionCommMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                            (@LinearOrderedCommGroupWithZero.toCommGroupWithZero (@ValuationSubring.ValueGroup Ω inst_1 A)
                              (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A))))))))) →
            @LT.lt (@ValuationSubring.ValueGroup Ω inst_1 A)
              (@Preorder.toLT (@ValuationSubring.ValueGroup Ω inst_1 A)
                (@PartialOrder.toPreorder (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@SemilatticeInf.toPartialOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@Lattice.toSemilatticeInf (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@DistribLattice.toLattice (@ValuationSubring.ValueGroup Ω inst_1 A)
                        (@instDistribLatticeOfLinearOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                          (@LinearOrderedCommMonoidWithZero.toLinearOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                            (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                              (@ValuationSubring.ValueGroup Ω inst_1 A)

                              (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))))))))
              (@DFunLike.coe
                (@Valuation Ω (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                    (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A))
                  (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1)))
                Ω (fun (x : Ω) ↦ @ValuationSubring.ValueGroup Ω inst_1 A)
                (@Valuation.instFunLike Ω (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1))
                  (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                    (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))
                (@ValuationSubring.valuation Ω inst_1 A)
                (@HSub.hSub Ω Ω Ω
                  (@instHSub Ω
                    (@SubNegMonoid.toSub Ω
                      (@AddGroup.toSubNegMonoid Ω
                        (@AddGroupWithOne.toAddGroup Ω
                          (@Ring.toAddGroupWithOne Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1)))))))
                  (@DFunLike.coe (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2) Ω (fun (x : Ω) ↦ Ω)
                    (@AlgEquiv.instFunLike F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                      inst_2 inst_2)
                    (@OfNat.ofNat (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2) (nat_lit 1)
                      (@One.toOfNat1 (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                        (@MulOne.toOne (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                          (@MulOneClass.toMulOne (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                            (@Monoid.toMulOneClass (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                              (@DivInvMonoid.toMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                                (@Group.toDivInvMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                                  (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                                    (@DivisionSemiring.toSemiring Ω
                                      (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                                    inst_2))))))))
                    x)
                  x))
              (@OfNat.ofNat (@ValuationSubring.ValueGroup Ω inst_1 A) (nat_lit 1)
                (@One.toOfNat1 (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@InvOneClass.toOne (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@DivInvOneMonoid.toInvOneClass (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@DivisionMonoid.toDivInvOneMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                        (@DivisionCommMonoid.toDivisionMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                          (@CommGroupWithZero.toDivisionCommMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                            (@LinearOrderedCommGroupWithZero.toCommGroupWithZero (@ValuationSubring.ValueGroup Ω inst_1 A)
                              (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))))))))) := by sorry

alias «UpperTheory».«Reformulated».«B».«RootEquality».«aux12».«» := P2M_UpperTheory_Reformulated_B_RootEquality_aux12__e5c97aa8560b
