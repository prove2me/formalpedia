-- Prove2me | Theorems.hex_29.hex_05.Thm_UpperTheory_Reformulated_B_CoboundaryOfGenerator_cobOfGen
-- name    : UpperTheory.Reformulated.B.CoboundaryOfGenerator.cobOfGen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T20:01:35.546315+00:00
-- url     : https://prove2.me/theorems/2905f1c8-f211-55ca-a6ad-01e3e442ed41
-- title:
--   Coboundary Of Generator: cob Of Gen
-- statement:
--   The Coboundary Of Generator construction uses the cob Of Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CoboundaryOfGenerator.lean#L1067-L1701
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CoboundaryOfGenerator.lean#L1067-L1701

import Theorems.hex_c2.hex_bd.Thm_P2M_UpperTheory_Reformulated_B_CoboundaryOfGenerator_aux6__2b2d545d0615
import Mathlib
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryOfGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.CoboundaryOfGenerator.cobOfGen :
    ∀ (l : Nat) [inst : Fact (Nat.Prime l)] (Γ : Type) [inst_1 : Group Γ] [inst_2 : TopologicalSpace Γ]
      [@IsTopologicalGroup Γ inst_2 inst_1] [@CompactSpace Γ inst_2]
      (χ :
        @MonoidHom Γ
          (@Units (@PadicInt l inst)
            (@Semiring.toMonoid (@PadicInt l inst)
              (@CommSemiring.toSemiring (@PadicInt l inst)
                (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
          (@MulOneClass.toMulOne Γ (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
          (@MulOneClass.toMulOne
            (@Units (@PadicInt l inst)
              (@Semiring.toMonoid (@PadicInt l inst)
                (@CommSemiring.toSemiring (@PadicInt l inst)
                  (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
            (@Units.instMulOneClass (@PadicInt l inst)
              (@Semiring.toMonoid (@PadicInt l inst)
                (@CommSemiring.toSemiring (@PadicInt l inst)
                  (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))))
      (R M : Type) [inst_5 : CommRing R] [inst_6 : AddCommGroup M]
      [inst_7 :
        @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
          (@AddCommGroup.toAddCommMonoid M inst_6)]
      [inst_8 : TopologicalSpace M] [inst_9 : @DiscreteTopology M inst_8]
      (ρ :
        @Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
          (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1)) (@AddCommGroup.toAddCommMonoid M inst_6) inst_7)
      (γ : Γ),
      @Continuous Γ
          (@Units (@PadicInt l inst)
            (@Semiring.toMonoid (@PadicInt l inst)
              (@CommSemiring.toSemiring (@PadicInt l inst)
                (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
          inst_2
          (@Units.instTopologicalSpaceUnits (@PadicInt l inst)
            (@UniformSpace.toTopologicalSpace (@PadicInt l inst)
              (@PseudoMetricSpace.toUniformSpace (@PadicInt l inst)
                (@SeminormedRing.toPseudoMetricSpace (@PadicInt l inst)
                  (@SeminormedCommRing.toSeminormedRing (@PadicInt l inst)
                    (@NormedCommRing.toSeminormedCommRing (@PadicInt l inst) (@PadicInt.instNormedCommRing l inst))))))
            (@Semiring.toMonoid (@PadicInt l inst)
              (@CommSemiring.toSemiring (@PadicInt l inst)
                (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
          (@DFunLike.coe
            (@MonoidHom Γ
              (@Units (@PadicInt l inst)
                (@Semiring.toMonoid (@PadicInt l inst)
                  (@CommSemiring.toSemiring (@PadicInt l inst)
                    (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
              (@MulOneClass.toMulOne Γ
                (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
              (@MulOneClass.toMulOne
                (@Units (@PadicInt l inst)
                  (@Semiring.toMonoid (@PadicInt l inst)
                    (@CommSemiring.toSemiring (@PadicInt l inst)
                      (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                (@Units.instMulOneClass (@PadicInt l inst)
                  (@Semiring.toMonoid (@PadicInt l inst)
                    (@CommSemiring.toSemiring (@PadicInt l inst)
                      (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))))
            Γ
            (fun (x : Γ) ↦
              @Units (@PadicInt l inst)
                (@Semiring.toMonoid (@PadicInt l inst)
                  (@CommSemiring.toSemiring (@PadicInt l inst)
                    (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
            (@MonoidHom.instFunLike Γ
              (@Units (@PadicInt l inst)
                (@Semiring.toMonoid (@PadicInt l inst)
                  (@CommSemiring.toSemiring (@PadicInt l inst)
                    (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
              (@MulOneClass.toMulOne Γ
                (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
              (@MulOneClass.toMulOne
                (@Units (@PadicInt l inst)
                  (@Semiring.toMonoid (@PadicInt l inst)
                    (@CommSemiring.toSemiring (@PadicInt l inst)
                      (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                (@Units.instMulOneClass (@PadicInt l inst)
                  (@Semiring.toMonoid (@PadicInt l inst)
                    (@CommSemiring.toSemiring (@PadicInt l inst)
                      (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))))
            χ) →
        @UpperTheory.Reformulated.B.CoboundaryOfGenerator.ContAction R inst_5 Γ inst_1 inst_2 M inst_6 inst_7 inst_8 ρ →
          (∀ (g : Γ),
              @Eq
                  (@Units (@PadicInt l inst)
                    (@Semiring.toMonoid (@PadicInt l inst)
                      (@CommSemiring.toSemiring (@PadicInt l inst)
                        (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                  (@DFunLike.coe
                    (@MonoidHom Γ
                      (@Units (@PadicInt l inst)
                        (@Semiring.toMonoid (@PadicInt l inst)
                          (@CommSemiring.toSemiring (@PadicInt l inst)
                            (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                      (@MulOneClass.toMulOne Γ
                        (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                      (@MulOneClass.toMulOne
                        (@Units (@PadicInt l inst)
                          (@Semiring.toMonoid (@PadicInt l inst)
                            (@CommSemiring.toSemiring (@PadicInt l inst)
                              (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                        (@Units.instMulOneClass (@PadicInt l inst)
                          (@Semiring.toMonoid (@PadicInt l inst)
                            (@CommSemiring.toSemiring (@PadicInt l inst)
                              (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))))
                    Γ
                    (fun (x : Γ) ↦
                      @Units (@PadicInt l inst)
                        (@Semiring.toMonoid (@PadicInt l inst)
                          (@CommSemiring.toSemiring (@PadicInt l inst)
                            (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                    (@MonoidHom.instFunLike Γ
                      (@Units (@PadicInt l inst)
                        (@Semiring.toMonoid (@PadicInt l inst)
                          (@CommSemiring.toSemiring (@PadicInt l inst)
                            (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                      (@MulOneClass.toMulOne Γ
                        (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                      (@MulOneClass.toMulOne
                        (@Units (@PadicInt l inst)
                          (@Semiring.toMonoid (@PadicInt l inst)
                            (@CommSemiring.toSemiring (@PadicInt l inst)
                              (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                        (@Units.instMulOneClass (@PadicInt l inst)
                          (@Semiring.toMonoid (@PadicInt l inst)
                            (@CommSemiring.toSemiring (@PadicInt l inst)
                              (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))))
                    χ g)
                  (@OfNat.ofNat
                    (@Units (@PadicInt l inst)
                      (@Semiring.toMonoid (@PadicInt l inst)
                        (@CommSemiring.toSemiring (@PadicInt l inst)
                          (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                    (nat_lit 1)
                    (@One.toOfNat1
                      (@Units (@PadicInt l inst)
                        (@Semiring.toMonoid (@PadicInt l inst)
                          (@CommSemiring.toSemiring (@PadicInt l inst)
                            (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                      (@Units.instOne (@PadicInt l inst)
                        (@Semiring.toMonoid (@PadicInt l inst)
                          (@CommSemiring.toSemiring (@PadicInt l inst)
                            (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst))))))) →
                ∀ (m : M),
                  @Eq M
                    (@DFunLike.coe
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_6) (@AddCommGroup.toAddCommMonoid M inst_6) inst_7 inst_7)
                      M (fun (x : M) ↦ M)
                      (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                        (@AddCommGroup.toAddCommMonoid M inst_6) (@AddCommGroup.toAddCommMonoid M inst_6) inst_7 inst_7
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5)))))
                      (@DFunLike.coe
                        (@Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                          (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))
                          (@AddCommGroup.toAddCommMonoid M inst_6) inst_7)
                        Γ
                        (fun (x : Γ) ↦
                          @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_6) (@AddCommGroup.toAddCommMonoid M inst_6) inst_7
                            inst_7)
                        (@MonoidHom.instFunLike Γ
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_6) (@AddCommGroup.toAddCommMonoid M inst_6) inst_7
                            inst_7)
                          (@MulOneClass.toMulOne Γ
                            (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                          (@MulOneClass.toMulOne
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_6) (@AddCommGroup.toAddCommMonoid M inst_6) inst_7
                              inst_7)
                            (@MulZeroOneClass.toMulOneClass
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))))
                                M M (@AddCommGroup.toAddCommMonoid M inst_6) (@AddCommGroup.toAddCommMonoid M inst_6) inst_7
                                inst_7)
                              (@instMulZeroOneClassOfSemiring
                                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                                  (@RingHom.id R
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))))
                                  M M (@AddCommGroup.toAddCommMonoid M inst_6) (@AddCommGroup.toAddCommMonoid M inst_6)
                                  inst_7 inst_7)
                                (@Module.End.instSemiring R M
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                                  (@AddCommGroup.toAddCommMonoid M inst_6) inst_7)))))
                        ρ g)
                      m)
                    m) →
            (∀ (g : Γ),
                @Membership.mem
                  (@Units (@PadicInt l inst)
                    (@Semiring.toMonoid (@PadicInt l inst)
                      (@CommSemiring.toSemiring (@PadicInt l inst)
                        (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                  (@Subgroup
                    (@Units (@PadicInt l inst)
                      (@Semiring.toMonoid (@PadicInt l inst)
                        (@CommSemiring.toSemiring (@PadicInt l inst)
                          (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                    (@Units.instGroup (@PadicInt l inst)
                      (@Semiring.toMonoid (@PadicInt l inst)
                        (@CommSemiring.toSemiring (@PadicInt l inst)
                          (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst))))))
                  (@SetLike.instMembership
                    (@Subgroup
                      (@Units (@PadicInt l inst)
                        (@Semiring.toMonoid (@PadicInt l inst)
                          (@CommSemiring.toSemiring (@PadicInt l inst)
                            (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                      (@Units.instGroup (@PadicInt l inst)
                        (@Semiring.toMonoid (@PadicInt l inst)
                          (@CommSemiring.toSemiring (@PadicInt l inst)
                            (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst))))))
                    (@Units (@PadicInt l inst)
                      (@Semiring.toMonoid (@PadicInt l inst)
                        (@CommSemiring.toSemiring (@PadicInt l inst)
                          (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                    (@Subgroup.instSetLike
                      (@Units (@PadicInt l inst)
                        (@Semiring.toMonoid (@PadicInt l inst)
                          (@CommSemiring.toSemiring (@PadicInt l inst)
                            (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                      (@Units.instGroup (@PadicInt l inst)
                        (@Semiring.toMonoid (@PadicInt l inst)
                          (@CommSemiring.toSemiring (@PadicInt l inst)
                            (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))))
                  (@Subgroup.topologicalClosure
                    (@Units (@PadicInt l inst)
                      (@Semiring.toMonoid (@PadicInt l inst)
                        (@CommSemiring.toSemiring (@PadicInt l inst)
                          (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                    (@Units.instTopologicalSpaceUnits (@PadicInt l inst)
                      (@UniformSpace.toTopologicalSpace (@PadicInt l inst)
                        (@PseudoMetricSpace.toUniformSpace (@PadicInt l inst)
                          (@SeminormedRing.toPseudoMetricSpace (@PadicInt l inst)
                            (@SeminormedCommRing.toSeminormedRing (@PadicInt l inst)
                              (@NormedCommRing.toSeminormedCommRing (@PadicInt l inst)
                                (@PadicInt.instNormedCommRing l inst))))))
                      (@Semiring.toMonoid (@PadicInt l inst)
                        (@CommSemiring.toSemiring (@PadicInt l inst)
                          (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                    (@Units.instGroup (@PadicInt l inst)
                      (@Semiring.toMonoid (@PadicInt l inst)
                        (@CommSemiring.toSemiring (@PadicInt l inst)
                          (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                    (@Units.instIsTopologicalGroupOfContinuousMul (@PadicInt l inst)
                      (@Semiring.toMonoid (@PadicInt l inst)
                        (@CommSemiring.toSemiring (@PadicInt l inst)
                          (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst))))
                      (@UniformSpace.toTopologicalSpace (@PadicInt l inst)
                        (@PseudoMetricSpace.toUniformSpace (@PadicInt l inst)
                          (@SeminormedRing.toPseudoMetricSpace (@PadicInt l inst)
                            (@SeminormedCommRing.toSeminormedRing (@PadicInt l inst)
                              (@NormedCommRing.toSeminormedCommRing (@PadicInt l inst)
                                (@PadicInt.instNormedCommRing l inst))))))
                      (@IsTopologicalSemiring.toContinuousMul (@PadicInt l inst)
                        (@UniformSpace.toTopologicalSpace (@PadicInt l inst)
                          (@PseudoMetricSpace.toUniformSpace (@PadicInt l inst)
                            (@SeminormedRing.toPseudoMetricSpace (@PadicInt l inst)
                              (@SeminormedCommRing.toSeminormedRing (@PadicInt l inst)
                                (@NormedCommRing.toSeminormedCommRing (@PadicInt l inst)
                                  (@PadicInt.instNormedCommRing l inst))))))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring (@PadicInt l inst)
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@PadicInt l inst)
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@PadicInt l inst)
                              (@CommRing.toNonUnitalCommRing (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                        (@IsTopologicalRing.toIsTopologicalSemiring (@PadicInt l inst)
                          (@UniformSpace.toTopologicalSpace (@PadicInt l inst)
                            (@PseudoMetricSpace.toUniformSpace (@PadicInt l inst)
                              (@SeminormedRing.toPseudoMetricSpace (@PadicInt l inst)
                                (@SeminormedCommRing.toSeminormedRing (@PadicInt l inst)
                                  (@NormedCommRing.toSeminormedCommRing (@PadicInt l inst)
                                    (@PadicInt.instNormedCommRing l inst))))))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (@PadicInt l inst)
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing (@PadicInt l inst)
                              (@CommRing.toNonUnitalCommRing (@PadicInt l inst) (@PadicInt.instCommRing l inst))))
                          (@NonUnitalSeminormedRing.toIsTopologicalRing (@PadicInt l inst)
                            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing (@PadicInt l inst)
                              (@SeminormedCommRing.toNonUnitalSeminormedCommRing (@PadicInt l inst)
                                (@NormedCommRing.toSeminormedCommRing (@PadicInt l inst)
                                  (@PadicInt.instNormedCommRing l inst))))))))
                    (@Subgroup.zpowers
                      (@Units (@PadicInt l inst)
                        (@Semiring.toMonoid (@PadicInt l inst)
                          (@CommSemiring.toSemiring (@PadicInt l inst)
                            (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                      (@Units.instGroup (@PadicInt l inst)
                        (@Semiring.toMonoid (@PadicInt l inst)
                          (@CommSemiring.toSemiring (@PadicInt l inst)
                            (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                      (@DFunLike.coe
                        (@MonoidHom Γ
                          (@Units (@PadicInt l inst)
                            (@Semiring.toMonoid (@PadicInt l inst)
                              (@CommSemiring.toSemiring (@PadicInt l inst)
                                (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                          (@MulOneClass.toMulOne Γ
                            (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                          (@MulOneClass.toMulOne
                            (@Units (@PadicInt l inst)
                              (@Semiring.toMonoid (@PadicInt l inst)
                                (@CommSemiring.toSemiring (@PadicInt l inst)
                                  (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                            (@Units.instMulOneClass (@PadicInt l inst)
                              (@Semiring.toMonoid (@PadicInt l inst)
                                (@CommSemiring.toSemiring (@PadicInt l inst)
                                  (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))))
                        Γ
                        (fun (x : Γ) ↦
                          @Units (@PadicInt l inst)
                            (@Semiring.toMonoid (@PadicInt l inst)
                              (@CommSemiring.toSemiring (@PadicInt l inst)
                                (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                        (@MonoidHom.instFunLike Γ
                          (@Units (@PadicInt l inst)
                            (@Semiring.toMonoid (@PadicInt l inst)
                              (@CommSemiring.toSemiring (@PadicInt l inst)
                                (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                          (@MulOneClass.toMulOne Γ
                            (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                          (@MulOneClass.toMulOne
                            (@Units (@PadicInt l inst)
                              (@Semiring.toMonoid (@PadicInt l inst)
                                (@CommSemiring.toSemiring (@PadicInt l inst)
                                  (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                            (@Units.instMulOneClass (@PadicInt l inst)
                              (@Semiring.toMonoid (@PadicInt l inst)
                                (@CommSemiring.toSemiring (@PadicInt l inst)
                                  (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))))
                        χ γ)))
                  (@DFunLike.coe
                    (@MonoidHom Γ
                      (@Units (@PadicInt l inst)
                        (@Semiring.toMonoid (@PadicInt l inst)
                          (@CommSemiring.toSemiring (@PadicInt l inst)
                            (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                      (@MulOneClass.toMulOne Γ
                        (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                      (@MulOneClass.toMulOne
                        (@Units (@PadicInt l inst)
                          (@Semiring.toMonoid (@PadicInt l inst)
                            (@CommSemiring.toSemiring (@PadicInt l inst)
                              (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                        (@Units.instMulOneClass (@PadicInt l inst)
                          (@Semiring.toMonoid (@PadicInt l inst)
                            (@CommSemiring.toSemiring (@PadicInt l inst)
                              (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))))
                    Γ
                    (fun (x : Γ) ↦
                      @Units (@PadicInt l inst)
                        (@Semiring.toMonoid (@PadicInt l inst)
                          (@CommSemiring.toSemiring (@PadicInt l inst)
                            (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                    (@MonoidHom.instFunLike Γ
                      (@Units (@PadicInt l inst)
                        (@Semiring.toMonoid (@PadicInt l inst)
                          (@CommSemiring.toSemiring (@PadicInt l inst)
                            (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                      (@MulOneClass.toMulOne Γ
                        (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                      (@MulOneClass.toMulOne
                        (@Units (@PadicInt l inst)
                          (@Semiring.toMonoid (@PadicInt l inst)
                            (@CommSemiring.toSemiring (@PadicInt l inst)
                              (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                        (@Units.instMulOneClass (@PadicInt l inst)
                          (@Semiring.toMonoid (@PadicInt l inst)
                            (@CommSemiring.toSemiring (@PadicInt l inst)
                              (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))))
                    χ g)) →
              (@Function.Surjective M M fun (m : M) ↦
                  @HSub.hSub M M M
                    (@instHSub M (@SubNegMonoid.toSub M (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_6))))
                    (@DFunLike.coe
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_6) (@AddCommGroup.toAddCommMonoid M inst_6) inst_7 inst_7)
                      M (fun (x : M) ↦ M)
                      (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                        (@AddCommGroup.toAddCommMonoid M inst_6) (@AddCommGroup.toAddCommMonoid M inst_6) inst_7 inst_7
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5)))))
                      (@DFunLike.coe
                        (@Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                          (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))
                          (@AddCommGroup.toAddCommMonoid M inst_6) inst_7)
                        Γ
                        (fun (x : Γ) ↦
                          @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_6) (@AddCommGroup.toAddCommMonoid M inst_6) inst_7
                            inst_7)
                        (@MonoidHom.instFunLike Γ
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_6) (@AddCommGroup.toAddCommMonoid M inst_6) inst_7
                            inst_7)
                          (@MulOneClass.toMulOne Γ
                            (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                          (@MulOneClass.toMulOne
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_6) (@AddCommGroup.toAddCommMonoid M inst_6) inst_7
                              inst_7)
                            (@MulZeroOneClass.toMulOneClass
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))))
                                M M (@AddCommGroup.toAddCommMonoid M inst_6) (@AddCommGroup.toAddCommMonoid M inst_6) inst_7
                                inst_7)
                              (@instMulZeroOneClassOfSemiring
                                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                                  (@RingHom.id R
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))))
                                  M M (@AddCommGroup.toAddCommMonoid M inst_6) (@AddCommGroup.toAddCommMonoid M inst_6)
                                  inst_7 inst_7)
                                (@Module.End.instSemiring R M
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                                  (@AddCommGroup.toAddCommMonoid M inst_6) inst_7)))))
                        ρ γ)
                      m)
                    m) →
                ∀ (z : Γ → M),
                  @Membership.mem (Γ → M)
                      (@Submodule R (Γ → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                        (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_6)
                        (@Pi.Function.module Γ R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                          (@AddCommGroup.toAddCommMonoid M inst_6) inst_7))
                      (@SetLike.instMembership
                        (@Submodule R (Γ → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                          (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_6)
                          (@Pi.Function.module Γ R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                            (@AddCommGroup.toAddCommMonoid M inst_6) inst_7))
                        (Γ → M)
                        (@Submodule.setLike R (Γ → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                          (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_6)
                          (@Pi.Function.module Γ R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                            (@AddCommGroup.toAddCommMonoid M inst_6) inst_7)))
                      (@UpperTheory.Reformulated.B.CoboundaryOfGenerator.Z1 R inst_5 Γ inst_1 inst_2 M inst_6 inst_7 inst_8
                        (@topologicalAddGroup_of_discreteTopology M inst_8 (@AddCommGroup.toAddGroup M inst_6) inst_9)
                        (@_root_.P2M_UpperTheory_Reformulated_B_CoboundaryOfGenerator_aux6__2b2d545d0615 R M
                          (@SMulZeroClass.toSMul R M
                            (@AddZero.toZero M
                              (@AddZeroClass.toAddZero M
                                (@AddMonoid.toAddZeroClass M
                                  (@SubNegMonoid.toAddMonoid M
                                    (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_6))))))
                            (@DistribSMul.toSMulZeroClass R M
                              (@AddMonoid.toAddZeroClass M
                                (@SubNegMonoid.toAddMonoid M
                                  (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_6))))
                              (@DistribMulAction.toDistribSMul R M
                                (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5)))
                                (@SubNegMonoid.toAddMonoid M
                                  (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_6)))
                                (@Module.toDistribMulAction R M
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                                  (@AddCommGroup.toAddCommMonoid M inst_6) inst_7))))
                          inst_8 inst_9)
                        ρ)
                      z →
                    (∀ (g : Γ),
                        @Eq
                            (@Units (@PadicInt l inst)
                              (@Semiring.toMonoid (@PadicInt l inst)
                                (@CommSemiring.toSemiring (@PadicInt l inst)
                                  (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                            (@DFunLike.coe
                              (@MonoidHom Γ
                                (@Units (@PadicInt l inst)
                                  (@Semiring.toMonoid (@PadicInt l inst)
                                    (@CommSemiring.toSemiring (@PadicInt l inst)
                                      (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                                (@MulOneClass.toMulOne Γ
                                  (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                                (@MulOneClass.toMulOne
                                  (@Units (@PadicInt l inst)
                                    (@Semiring.toMonoid (@PadicInt l inst)
                                      (@CommSemiring.toSemiring (@PadicInt l inst)
                                        (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                                  (@Units.instMulOneClass (@PadicInt l inst)
                                    (@Semiring.toMonoid (@PadicInt l inst)
                                      (@CommSemiring.toSemiring (@PadicInt l inst)
                                        (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))))
                              Γ
                              (fun (x : Γ) ↦
                                @Units (@PadicInt l inst)
                                  (@Semiring.toMonoid (@PadicInt l inst)
                                    (@CommSemiring.toSemiring (@PadicInt l inst)
                                      (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                              (@MonoidHom.instFunLike Γ
                                (@Units (@PadicInt l inst)
                                  (@Semiring.toMonoid (@PadicInt l inst)
                                    (@CommSemiring.toSemiring (@PadicInt l inst)
                                      (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                                (@MulOneClass.toMulOne Γ
                                  (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                                (@MulOneClass.toMulOne
                                  (@Units (@PadicInt l inst)
                                    (@Semiring.toMonoid (@PadicInt l inst)
                                      (@CommSemiring.toSemiring (@PadicInt l inst)
                                        (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                                  (@Units.instMulOneClass (@PadicInt l inst)
                                    (@Semiring.toMonoid (@PadicInt l inst)
                                      (@CommSemiring.toSemiring (@PadicInt l inst)
                                        (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))))
                              χ g)
                            (@OfNat.ofNat
                              (@Units (@PadicInt l inst)
                                (@Semiring.toMonoid (@PadicInt l inst)
                                  (@CommSemiring.toSemiring (@PadicInt l inst)
                                    (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                              (nat_lit 1)
                              (@One.toOfNat1
                                (@Units (@PadicInt l inst)
                                  (@Semiring.toMonoid (@PadicInt l inst)
                                    (@CommSemiring.toSemiring (@PadicInt l inst)
                                      (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst)))))
                                (@Units.instOne (@PadicInt l inst)
                                  (@Semiring.toMonoid (@PadicInt l inst)
                                    (@CommSemiring.toSemiring (@PadicInt l inst)
                                      (@CommRing.toCommSemiring (@PadicInt l inst) (@PadicInt.instCommRing l inst))))))) →
                          @Eq M (z g)
                            (@OfNat.ofNat M (nat_lit 0)
                              (@Zero.toOfNat0 M
                                (@NegZeroClass.toZero M
                                  (@SubNegZeroMonoid.toNegZeroClass M
                                    (@SubtractionMonoid.toSubNegZeroMonoid M
                                      (@SubtractionCommMonoid.toSubtractionMonoid M
                                        (@AddCommGroup.toDivisionAddCommMonoid M inst_6)))))))) →
                      @Membership.mem (Γ → M)
                        (@Submodule R (Γ → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                          (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_6)
                          (@Pi.Function.module Γ R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                            (@AddCommGroup.toAddCommMonoid M inst_6) inst_7))
                        (@SetLike.instMembership
                          (@Submodule R (Γ → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                            (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_6)
                            (@Pi.Function.module Γ R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                              (@AddCommGroup.toAddCommMonoid M inst_6) inst_7))
                          (Γ → M)
                          (@Submodule.setLike R (Γ → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                            (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_6)
                            (@Pi.Function.module Γ R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_5))
                              (@AddCommGroup.toAddCommMonoid M inst_6) inst_7)))
                        (@UpperTheory.Reformulated.B.CoboundaryOfGenerator.B1 R inst_5 Γ inst_1 M inst_6 inst_7 ρ) z := by sorry
