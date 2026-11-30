-- Prove2me | Theorems.hex_0d.hex_a0.Thm_UpperTheory_Reformulated_B_Qi38_irr_map
-- name    : UpperTheory.Reformulated.B.Qi38.irr_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:46.051935+00:00
-- url     : https://prove2.me/theorems/0da02735-f6de-5b81-8f18-0c1f81c47058
-- title:
--   Qi38: irr map
-- statement:
--   The Qi38 construction uses the irr map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrrMap.lean#L205-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrrMap.lean#L205-L399

import Mathlib
import Definitions.hex_c2.hex_76.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrrMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [local instance] UpperTheory.Reformulated.B.Qi38.modFun

theorem UpperTheory.Reformulated.B.Qi38.irr_map :
    ∀ {Γ E E' : Type} [inst : Group Γ] [inst_1 : Field E] [inst_2 : Field E']
      (f :
        @RingHom E E'
          (@Semiring.toNonAssocSemiring E
            (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_1))))
          (@Semiring.toNonAssocSemiring E'
            (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2)))))
      {n : Nat}
      (r :
        @MonoidHom Γ (Matrix (Fin n) (Fin n) E)
          (@MulOneClass.toMulOne Γ (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst))))
          (@Matrix.instMulOneOfFintypeOfDecidableEqOfAddCommMonoid (Fin n) E (Fin.fintype n) (instDecidableEqFin n)
            (@MulOneClass.toMulOne E
              (@MulZeroOneClass.toMulOneClass E
                (@instMulZeroOneClassOfSemiring E
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_1))))))
            (@Semiring.toAddCommMonoid E
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_1)))))),
      @UpperTheory.Reformulated.B.Qi38.Irr E (@Field.toCommRing E inst_1) Γ inst (Fin n) (Fin.fintype n) (instDecidableEqFin n) r →
        ∀
          (N :
            @Submodule E' (Fin n → E')
              (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2)))
              (@Pi.addCommMonoid (Fin n) (fun (a : Fin n) ↦ E') fun (i : Fin n) ↦
                @Semiring.toAddCommMonoid E'
                  (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2))))
              (@UpperTheory.Reformulated.B.Qi38.modFun E' E' (Fin n) (@Field.toCommRing E' inst_2)
                (@Ring.toAddCommGroup E' (@DivisionRing.toRing E' (@Field.toDivisionRing E' inst_2)))
                (@Semiring.toModule E'
                  (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2)))))),
          (∀ (g : Γ) (v : Fin n → E'),
              @Membership.mem (Fin n → E')
                  (@Submodule E' (Fin n → E')
                    (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2)))
                    (@Pi.addCommMonoid (Fin n) (fun (a : Fin n) ↦ E') fun (i : Fin n) ↦
                      @Semiring.toAddCommMonoid E'
                        (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2))))
                    (@UpperTheory.Reformulated.B.Qi38.modFun E' E' (Fin n) (@Field.toCommRing E' inst_2)
                      (@Ring.toAddCommGroup E' (@DivisionRing.toRing E' (@Field.toDivisionRing E' inst_2)))
                      (@Semiring.toModule E'
                        (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2))))))
                  (@SetLike.instMembership
                    (@Submodule E' (Fin n → E')
                      (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2)))
                      (@Pi.addCommMonoid (Fin n) (fun (a : Fin n) ↦ E') fun (i : Fin n) ↦
                        @Semiring.toAddCommMonoid E'
                          (@DivisionSemiring.toSemiring E'
                            (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2))))
                      (@UpperTheory.Reformulated.B.Qi38.modFun E' E' (Fin n) (@Field.toCommRing E' inst_2)
                        (@Ring.toAddCommGroup E' (@DivisionRing.toRing E' (@Field.toDivisionRing E' inst_2)))
                        (@Semiring.toModule E'
                          (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2))))))
                    (Fin n → E')
                    (@Submodule.setLike E' (Fin n → E')
                      (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2)))
                      (@Pi.addCommMonoid (Fin n) (fun (a : Fin n) ↦ E') fun (i : Fin n) ↦
                        @Semiring.toAddCommMonoid E'
                          (@DivisionSemiring.toSemiring E'
                            (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2))))
                      (@UpperTheory.Reformulated.B.Qi38.modFun E' E' (Fin n) (@Field.toCommRing E' inst_2)
                        (@Ring.toAddCommGroup E' (@DivisionRing.toRing E' (@Field.toDivisionRing E' inst_2)))
                        (@Semiring.toModule E'
                          (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2)))))))
                  N v →
                @Membership.mem (Fin n → E')
                  (@Submodule E' (Fin n → E')
                    (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2)))
                    (@Pi.addCommMonoid (Fin n) (fun (a : Fin n) ↦ E') fun (i : Fin n) ↦
                      @Semiring.toAddCommMonoid E'
                        (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2))))
                    (@UpperTheory.Reformulated.B.Qi38.modFun E' E' (Fin n) (@Field.toCommRing E' inst_2)
                      (@Ring.toAddCommGroup E' (@DivisionRing.toRing E' (@Field.toDivisionRing E' inst_2)))
                      (@Semiring.toModule E'
                        (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2))))))
                  (@SetLike.instMembership
                    (@Submodule E' (Fin n → E')
                      (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2)))
                      (@Pi.addCommMonoid (Fin n) (fun (a : Fin n) ↦ E') fun (i : Fin n) ↦
                        @Semiring.toAddCommMonoid E'
                          (@DivisionSemiring.toSemiring E'
                            (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2))))
                      (@UpperTheory.Reformulated.B.Qi38.modFun E' E' (Fin n) (@Field.toCommRing E' inst_2)
                        (@Ring.toAddCommGroup E' (@DivisionRing.toRing E' (@Field.toDivisionRing E' inst_2)))
                        (@Semiring.toModule E'
                          (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2))))))
                    (Fin n → E')
                    (@Submodule.setLike E' (Fin n → E')
                      (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2)))
                      (@Pi.addCommMonoid (Fin n) (fun (a : Fin n) ↦ E') fun (i : Fin n) ↦
                        @Semiring.toAddCommMonoid E'
                          (@DivisionSemiring.toSemiring E'
                            (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2))))
                      (@UpperTheory.Reformulated.B.Qi38.modFun E' E' (Fin n) (@Field.toCommRing E' inst_2)
                        (@Ring.toAddCommGroup E' (@DivisionRing.toRing E' (@Field.toDivisionRing E' inst_2)))
                        (@Semiring.toModule E'
                          (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2)))))))
                  N
                  (@Matrix.mulVec (Fin n) (Fin n) E'
                    (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring E'
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing E'
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing E'
                          (@CommRing.toNonUnitalCommRing E' (@Field.toCommRing E' inst_2)))))
                    (Fin.fintype n)
                    (@DFunLike.coe
                      (@MonoidHom Γ (Matrix (Fin n) (Fin n) E')
                        (@MulOneClass.toMulOne Γ
                          (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst))))
                        (@Matrix.instMulOneOfFintypeOfDecidableEqOfAddCommMonoid (Fin n) E' (Fin.fintype n)
                          (instDecidableEqFin n)
                          (@MulOneClass.toMulOne E'
                            (@MulZeroOneClass.toMulOneClass E'
                              (@instMulZeroOneClassOfSemiring E'
                                (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2))))))
                          (@Semiring.toAddCommMonoid E'
                            (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2))))))
                      Γ (fun (x : Γ) ↦ Matrix (Fin n) (Fin n) E')
                      (@MonoidHom.instFunLike Γ (Matrix (Fin n) (Fin n) E')
                        (@MulOneClass.toMulOne Γ
                          (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst))))
                        (@Matrix.instMulOneOfFintypeOfDecidableEqOfAddCommMonoid (Fin n) E' (Fin.fintype n)
                          (instDecidableEqFin n)
                          (@MulOneClass.toMulOne E'
                            (@MulZeroOneClass.toMulOneClass E'
                              (@instMulZeroOneClassOfSemiring E'
                                (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2))))))
                          (@Semiring.toAddCommMonoid E'
                            (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2))))))
                      (@UpperTheory.Reformulated.B.Qi38.mapRep E E' (@Field.toCommRing E inst_1) (@Field.toCommRing E' inst_2) Γ inst
                        (Fin n) (Fin.fintype n) (instDecidableEqFin n) f r)
                      g)
                    v)) →
            Or
              (@Eq
                (@Submodule E' (Fin n → E')
                  (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2)))
                  (@Pi.addCommMonoid (Fin n) (fun (a : Fin n) ↦ E') fun (i : Fin n) ↦
                    @Semiring.toAddCommMonoid E'
                      (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2))))
                  (@UpperTheory.Reformulated.B.Qi38.modFun E' E' (Fin n) (@Field.toCommRing E' inst_2)
                    (@Ring.toAddCommGroup E' (@DivisionRing.toRing E' (@Field.toDivisionRing E' inst_2)))
                    (@Semiring.toModule E'
                      (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2))))))
                N
                (@Bot.bot
                  (@Submodule E' (Fin n → E')
                    (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2)))
                    (@Pi.addCommMonoid (Fin n) (fun (a : Fin n) ↦ E') fun (i : Fin n) ↦
                      @Semiring.toAddCommMonoid E'
                        (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2))))
                    (@UpperTheory.Reformulated.B.Qi38.modFun E' E' (Fin n) (@Field.toCommRing E' inst_2)
                      (@Ring.toAddCommGroup E' (@DivisionRing.toRing E' (@Field.toDivisionRing E' inst_2)))
                      (@Semiring.toModule E'
                        (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2))))))
                  (@Submodule.instBot E' (Fin n → E')
                    (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2)))
                    (@Pi.addCommMonoid (Fin n) (fun (a : Fin n) ↦ E') fun (i : Fin n) ↦
                      @Semiring.toAddCommMonoid E'
                        (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2))))
                    (@UpperTheory.Reformulated.B.Qi38.modFun E' E' (Fin n) (@Field.toCommRing E' inst_2)
                      (@Ring.toAddCommGroup E' (@DivisionRing.toRing E' (@Field.toDivisionRing E' inst_2)))
                      (@Semiring.toModule E'
                        (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2))))))))
              (@Eq
                (@Submodule E' (Fin n → E')
                  (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2)))
                  (@Pi.addCommMonoid (Fin n) (fun (a : Fin n) ↦ E') fun (i : Fin n) ↦
                    @Semiring.toAddCommMonoid E'
                      (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2))))
                  (@UpperTheory.Reformulated.B.Qi38.modFun E' E' (Fin n) (@Field.toCommRing E' inst_2)
                    (@Ring.toAddCommGroup E' (@DivisionRing.toRing E' (@Field.toDivisionRing E' inst_2)))
                    (@Semiring.toModule E'
                      (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2))))))
                N
                (@Top.top
                  (@Submodule E' (Fin n → E')
                    (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2)))
                    (@Pi.addCommMonoid (Fin n) (fun (a : Fin n) ↦ E') fun (i : Fin n) ↦
                      @Semiring.toAddCommMonoid E'
                        (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2))))
                    (@UpperTheory.Reformulated.B.Qi38.modFun E' E' (Fin n) (@Field.toCommRing E' inst_2)
                      (@Ring.toAddCommGroup E' (@DivisionRing.toRing E' (@Field.toDivisionRing E' inst_2)))
                      (@Semiring.toModule E'
                        (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2))))))
                  (@Submodule.instTop E' (Fin n → E')
                    (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2)))
                    (@Pi.addCommMonoid (Fin n) (fun (a : Fin n) ↦ E') fun (i : Fin n) ↦
                      @Semiring.toAddCommMonoid E'
                        (@DivisionSemiring.toSemiring E' (@Semifield.toDivisionSemiring E' (@Field.toSemifield E' inst_2))))
                    (@UpperTheory.Reformulated.B.Qi38.modFun E' E' (Fin n) (@Field.toCommRing E' inst_2)
                      (@Ring.toAddCommGroup E' (@DivisionRing.toRing E' (@Field.toDivisionRing E' inst_2)))
                      (@Semiring.toModule E'
                        (@CommSemiring.toSemiring E' (@CommRing.toCommSemiring E' (@Field.toCommRing E' inst_2)))))))) := by sorry
