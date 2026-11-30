-- Prove2me | Theorems.hex_11.hex_cc.Thm_UpperTheory_Reformulated_B_FreeModuleQuotient_freeN_quot
-- name    : UpperTheory.Reformulated.B.FreeModuleQuotient.freeN_quot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:12:35.665253+00:00
-- url     : https://prove2.me/theorems/11ccefd6-e2a2-4f70-9f6f-0e0e56da8875
-- title:
--   Free Module Quotient: free N quot
-- statement:
--   The Free Module Quotient construction uses the free N quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FreeModuleQuotient.lean#L85-L2516
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FreeModuleQuotient.lean#L85-L2516

import Mathlib
import Definitions.hex_8b.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FreeModuleQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.FreeModuleQuotient.freeN_quot :
    ∀ {R S M : Type} [inst : CommRing R] [inst_1 : CommRing S] [inst_2 : AddCommGroup M]
      [inst_3 :
        @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@AddCommGroup.toAddCommMonoid M inst_2)]
      (s :
        @RingHom S R (@Semiring.toNonAssocSemiring S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
      (I K : @Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))),
      @LE.le (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
          (@Preorder.toLE (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
            (@PartialOrder.toPreorder (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
              (@Submodule.instPartialOrder S S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                (@Semiring.toAddCommMonoid S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                (@Semiring.toModule S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))))))
          I K →
        ∀ (c : Nat)
          (e :
            @AddEquiv M
              (Fin c →
                @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                  (@Ideal.instHasQuotient_1 S inst_1) I)
              (@AddCommMagma.toAdd M
                (@AddCommSemigroup.toAddCommMagma M
                  (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_2))))
              (@Pi.instAdd (Fin c)
                (fun (a : Fin c) ↦
                  @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                    (@Ideal.instHasQuotient_1 S inst_1) I)
                fun (i : Fin c) ↦
                @Distrib.toAdd
                  (@HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                    (@Ideal.instHasQuotient_1 S inst_1) I)
                  (@instDistribOfSemiring
                    (@HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                      (@Ideal.instHasQuotient_1 S inst_1) I)
                    (@Ideal.Quotient.semiring S inst_1 I)))),
          (∀ (z : S) (x : M),
              @Eq
                (Fin c →
                  @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                    (@Ideal.instHasQuotient_1 S inst_1) I)
                (@DFunLike.coe
                  (@AddEquiv M
                    (Fin c →
                      @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                        (@Ideal.instHasQuotient_1 S inst_1) I)
                    (@AddCommMagma.toAdd M
                      (@AddCommSemigroup.toAddCommMagma M
                        (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_2))))
                    (@Pi.instAdd (Fin c)
                      (fun (a : Fin c) ↦
                        @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Ideal.instHasQuotient_1 S inst_1) I)
                      fun (i : Fin c) ↦
                      @Distrib.toAdd
                        (@HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Ideal.instHasQuotient_1 S inst_1) I)
                        (@instDistribOfSemiring
                          (@HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) I)
                          (@Ideal.Quotient.semiring S inst_1 I))))
                  M
                  (fun (x : M) ↦
                    Fin c →
                      @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                        (@Ideal.instHasQuotient_1 S inst_1) I)
                  (@EquivLike.toFunLike
                    (@AddEquiv M
                      (Fin c →
                        @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Ideal.instHasQuotient_1 S inst_1) I)
                      (@AddCommMagma.toAdd M
                        (@AddCommSemigroup.toAddCommMagma M
                          (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_2))))
                      (@Pi.instAdd (Fin c)
                        (fun (a : Fin c) ↦
                          @HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) I)
                        fun (i : Fin c) ↦
                        @Distrib.toAdd
                          (@HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) I)
                          (@instDistribOfSemiring
                            (@HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) I)
                            (@Ideal.Quotient.semiring S inst_1 I))))
                    M
                    (Fin c →
                      @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                        (@Ideal.instHasQuotient_1 S inst_1) I)
                    (@AddEquiv.instEquivLike M
                      (Fin c →
                        @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Ideal.instHasQuotient_1 S inst_1) I)
                      (@AddCommMagma.toAdd M
                        (@AddCommSemigroup.toAddCommMagma M
                          (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_2))))
                      (@Pi.instAdd (Fin c)
                        (fun (a : Fin c) ↦
                          @HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) I)
                        fun (i : Fin c) ↦
                        @Distrib.toAdd
                          (@HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) I)
                          (@instDistribOfSemiring
                            (@HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) I)
                            (@Ideal.Quotient.semiring S inst_1 I)))))
                  e
                  (@HSMul.hSMul R M M
                    (@instHSMul R M
                      (@SMulZeroClass.toSMul R M
                        (@AddZero.toZero M
                          (@AddZeroClass.toAddZero M
                            (@AddMonoid.toAddZeroClass M
                              (@SubNegMonoid.toAddMonoid M
                                (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_2))))))
                        (@DistribSMul.toSMulZeroClass R M
                          (@AddMonoid.toAddZeroClass M
                            (@SubNegMonoid.toAddMonoid M (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_2))))
                          (@DistribMulAction.toDistribSMul R M
                            (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@SubNegMonoid.toAddMonoid M (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_2)))
                            (@Module.toDistribMulAction R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                    (@DFunLike.coe
                      (@RingHom S R
                        (@Semiring.toNonAssocSemiring S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      S (fun (x : S) ↦ R)
                      (@RingHom.instFunLike S R
                        (@Semiring.toNonAssocSemiring S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      s z)
                    x))
                (@HSMul.hSMul S
                  (Fin c →
                    @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                      (@Ideal.instHasQuotient_1 S inst_1) I)
                  (Fin c →
                    @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                      (@Ideal.instHasQuotient_1 S inst_1) I)
                  (@instHSMul S
                    (Fin c →
                      @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                        (@Ideal.instHasQuotient_1 S inst_1) I)
                    (@Function.hasSMul (Fin c) S
                      (@HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                        (@Ideal.instHasQuotient_1 S inst_1) I)
                      (@Submodule.Quotient.instSMul S S (@CommRing.toRing S inst_1)
                        (@Ring.toAddCommGroup S (@CommRing.toRing S inst_1))
                        (@Semiring.toModule S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))) I)))
                  z
                  (@DFunLike.coe
                    (@AddEquiv M
                      (Fin c →
                        @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Ideal.instHasQuotient_1 S inst_1) I)
                      (@AddCommMagma.toAdd M
                        (@AddCommSemigroup.toAddCommMagma M
                          (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_2))))
                      (@Pi.instAdd (Fin c)
                        (fun (a : Fin c) ↦
                          @HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) I)
                        fun (i : Fin c) ↦
                        @Distrib.toAdd
                          (@HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) I)
                          (@instDistribOfSemiring
                            (@HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) I)
                            (@Ideal.Quotient.semiring S inst_1 I))))
                    M
                    (fun (x : M) ↦
                      Fin c →
                        @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Ideal.instHasQuotient_1 S inst_1) I)
                    (@EquivLike.toFunLike
                      (@AddEquiv M
                        (Fin c →
                          @HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) I)
                        (@AddCommMagma.toAdd M
                          (@AddCommSemigroup.toAddCommMagma M
                            (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_2))))
                        (@Pi.instAdd (Fin c)
                          (fun (a : Fin c) ↦
                            @HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) I)
                          fun (i : Fin c) ↦
                          @Distrib.toAdd
                            (@HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) I)
                            (@instDistribOfSemiring
                              (@HasQuotient.Quotient S
                                (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Ideal.instHasQuotient_1 S inst_1) I)
                              (@Ideal.Quotient.semiring S inst_1 I))))
                      M
                      (Fin c →
                        @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Ideal.instHasQuotient_1 S inst_1) I)
                      (@AddEquiv.instEquivLike M
                        (Fin c →
                          @HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) I)
                        (@AddCommMagma.toAdd M
                          (@AddCommSemigroup.toAddCommMagma M
                            (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_2))))
                        (@Pi.instAdd (Fin c)
                          (fun (a : Fin c) ↦
                            @HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) I)
                          fun (i : Fin c) ↦
                          @Distrib.toAdd
                            (@HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) I)
                            (@instDistribOfSemiring
                              (@HasQuotient.Quotient S
                                (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Ideal.instHasQuotient_1 S inst_1) I)
                              (@Ideal.Quotient.semiring S inst_1 I)))))
                    e x))) →
            ∃ (e' :
              @AddEquiv
                (@HasQuotient.Quotient M
                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                  (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                  (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                    (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                      (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                        (@IsScalarTower.left R M
                          (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                          (@DistribMulAction.toMulAction R M
                            (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                            (@Module.toDistribMulAction R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                    (@Ideal.map S R
                      (@RingHom S R
                        (@Semiring.toNonAssocSemiring S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@RingHom.instFunLike S R
                        (@Semiring.toNonAssocSemiring S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      s K)
                    (@Top.top
                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                      (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                (Fin c →
                  @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                    (@Ideal.instHasQuotient_1 S inst_1) K)
                (@AddCommMagma.toAdd
                  (@HasQuotient.Quotient M
                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                    (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                    (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                      (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                        (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                          (@IsScalarTower.left R M
                            (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@DistribMulAction.toMulAction R M
                              (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                              (@Module.toDistribMulAction R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                      (@Ideal.map S R
                        (@RingHom S R
                          (@Semiring.toNonAssocSemiring S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.instFunLike S R
                          (@Semiring.toNonAssocSemiring S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        s K)
                      (@Top.top
                        (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                  (@AddCommSemigroup.toAddCommMagma
                    (@HasQuotient.Quotient M
                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                      (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                      (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                        (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                            (@IsScalarTower.left R M
                              (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@DistribMulAction.toMulAction R M
                                (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                (@Module.toDistribMulAction R M
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                        (@Ideal.map S R
                          (@RingHom S R
                            (@Semiring.toNonAssocSemiring S
                              (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@RingHom.instFunLike S R
                            (@Semiring.toNonAssocSemiring S
                              (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          s K)
                        (@Top.top
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                    (@AddCommMonoid.toAddCommSemigroup
                      (@HasQuotient.Quotient M
                        (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                        (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                              (@IsScalarTower.left R M
                                (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@DistribMulAction.toMulAction R M
                                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                  (@Module.toDistribMulAction R M
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                          (@Ideal.map S R
                            (@RingHom S R
                              (@Semiring.toNonAssocSemiring S
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.instFunLike S R
                              (@Semiring.toNonAssocSemiring S
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            s K)
                          (@Top.top
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                      (@Submodule.Quotient.addCommMonoid R M (@CommRing.toRing R inst) inst_2 inst_3
                        (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                              (@IsScalarTower.left R M
                                (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@DistribMulAction.toMulAction R M
                                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                  (@Module.toDistribMulAction R M
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                          (@Ideal.map S R
                            (@RingHom S R
                              (@Semiring.toNonAssocSemiring S
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.instFunLike S R
                              (@Semiring.toNonAssocSemiring S
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            s K)
                          (@Top.top
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))))
                (@Pi.instAdd (Fin c)
                  (fun (a : Fin c) ↦
                    @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                      (@Ideal.instHasQuotient_1 S inst_1) K)
                  fun (i : Fin c) ↦
                  @Distrib.toAdd
                    (@HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                      (@Ideal.instHasQuotient_1 S inst_1) K)
                    (@instDistribOfSemiring
                      (@HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                        (@Ideal.instHasQuotient_1 S inst_1) K)
                      (@Ideal.Quotient.semiring S inst_1 K)))),
              ∀ (a : S)
                (x :
                  @HasQuotient.Quotient M
                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                    (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                    (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                      (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                        (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                          (@IsScalarTower.left R M
                            (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@DistribMulAction.toMulAction R M
                              (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                              (@Module.toDistribMulAction R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                      (@Ideal.map S R
                        (@RingHom S R
                          (@Semiring.toNonAssocSemiring S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.instFunLike S R
                          (@Semiring.toNonAssocSemiring S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        s K)
                      (@Top.top
                        (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))),
                @Eq
                  (Fin c →
                    @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                      (@Ideal.instHasQuotient_1 S inst_1) K)
                  (@DFunLike.coe
                    (@AddEquiv
                      (@HasQuotient.Quotient M
                        (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                        (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                              (@IsScalarTower.left R M
                                (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@DistribMulAction.toMulAction R M
                                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                  (@Module.toDistribMulAction R M
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                          (@Ideal.map S R
                            (@RingHom S R
                              (@Semiring.toNonAssocSemiring S
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.instFunLike S R
                              (@Semiring.toNonAssocSemiring S
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            s K)
                          (@Top.top
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                      (Fin c →
                        @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Ideal.instHasQuotient_1 S inst_1) K)
                      (@AddCommMagma.toAdd
                        (@HasQuotient.Quotient M
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                          (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                (@IsScalarTower.left R M
                                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@DistribMulAction.toMulAction R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                    (@Module.toDistribMulAction R M
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                            (@Ideal.map S R
                              (@RingHom S R
                                (@Semiring.toNonAssocSemiring S
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.instFunLike S R
                                (@Semiring.toNonAssocSemiring S
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              s K)
                            (@Top.top
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                        (@AddCommSemigroup.toAddCommMagma
                          (@HasQuotient.Quotient M
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                            (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                  (@IsScalarTower.left R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@DistribMulAction.toMulAction R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                      (@Module.toDistribMulAction R M
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                              (@Ideal.map S R
                                (@RingHom S R
                                  (@Semiring.toNonAssocSemiring S
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.instFunLike S R
                                  (@Semiring.toNonAssocSemiring S
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                s K)
                              (@Top.top
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                          (@AddCommMonoid.toAddCommSemigroup
                            (@HasQuotient.Quotient M
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                              (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                    (@IsScalarTower.left R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@DistribMulAction.toMulAction R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                        (@Module.toDistribMulAction R M
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                (@Ideal.map S R
                                  (@RingHom S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.instFunLike S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  s K)
                                (@Top.top
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                            (@Submodule.Quotient.addCommMonoid R M (@CommRing.toRing R inst) inst_2 inst_3
                              (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                    (@IsScalarTower.left R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@DistribMulAction.toMulAction R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                        (@Module.toDistribMulAction R M
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                (@Ideal.map S R
                                  (@RingHom S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.instFunLike S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  s K)
                                (@Top.top
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))))
                      (@Pi.instAdd (Fin c)
                        (fun (a : Fin c) ↦
                          @HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) K)
                        fun (i : Fin c) ↦
                        @Distrib.toAdd
                          (@HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) K)
                          (@instDistribOfSemiring
                            (@HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) K)
                            (@Ideal.Quotient.semiring S inst_1 K))))
                    (@HasQuotient.Quotient M
                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                      (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                      (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                        (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                            (@IsScalarTower.left R M
                              (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@DistribMulAction.toMulAction R M
                                (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                (@Module.toDistribMulAction R M
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                        (@Ideal.map S R
                          (@RingHom S R
                            (@Semiring.toNonAssocSemiring S
                              (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@RingHom.instFunLike S R
                            (@Semiring.toNonAssocSemiring S
                              (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          s K)
                        (@Top.top
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                    (fun
                        (x :
                          @HasQuotient.Quotient M
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                            (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                  (@IsScalarTower.left R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@DistribMulAction.toMulAction R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                      (@Module.toDistribMulAction R M
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                              (@Ideal.map S R
                                (@RingHom S R
                                  (@Semiring.toNonAssocSemiring S
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.instFunLike S R
                                  (@Semiring.toNonAssocSemiring S
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                s K)
                              (@Top.top
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))) ↦
                      Fin c →
                        @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Ideal.instHasQuotient_1 S inst_1) K)
                    (@EquivLike.toFunLike
                      (@AddEquiv
                        (@HasQuotient.Quotient M
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                          (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                (@IsScalarTower.left R M
                                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@DistribMulAction.toMulAction R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                    (@Module.toDistribMulAction R M
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                            (@Ideal.map S R
                              (@RingHom S R
                                (@Semiring.toNonAssocSemiring S
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.instFunLike S R
                                (@Semiring.toNonAssocSemiring S
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              s K)
                            (@Top.top
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                        (Fin c →
                          @HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) K)
                        (@AddCommMagma.toAdd
                          (@HasQuotient.Quotient M
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                            (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                  (@IsScalarTower.left R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@DistribMulAction.toMulAction R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                      (@Module.toDistribMulAction R M
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                              (@Ideal.map S R
                                (@RingHom S R
                                  (@Semiring.toNonAssocSemiring S
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.instFunLike S R
                                  (@Semiring.toNonAssocSemiring S
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                s K)
                              (@Top.top
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                          (@AddCommSemigroup.toAddCommMagma
                            (@HasQuotient.Quotient M
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                              (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                    (@IsScalarTower.left R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@DistribMulAction.toMulAction R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                        (@Module.toDistribMulAction R M
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                (@Ideal.map S R
                                  (@RingHom S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.instFunLike S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  s K)
                                (@Top.top
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                            (@AddCommMonoid.toAddCommSemigroup
                              (@HasQuotient.Quotient M
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                                (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      M (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                      (@IsScalarTower.left R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@DistribMulAction.toMulAction R M
                                          (@Semiring.toMonoid R
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                          (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                          (@Module.toDistribMulAction R M
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                  (@Ideal.map S R
                                    (@RingHom S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@RingHom.instFunLike S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    s K)
                                  (@Top.top
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                              (@Submodule.Quotient.addCommMonoid R M (@CommRing.toRing R inst) inst_2 inst_3
                                (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      M (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                      (@IsScalarTower.left R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@DistribMulAction.toMulAction R M
                                          (@Semiring.toMonoid R
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                          (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                          (@Module.toDistribMulAction R M
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                  (@Ideal.map S R
                                    (@RingHom S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@RingHom.instFunLike S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    s K)
                                  (@Top.top
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))))
                        (@Pi.instAdd (Fin c)
                          (fun (a : Fin c) ↦
                            @HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) K)
                          fun (i : Fin c) ↦
                          @Distrib.toAdd
                            (@HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) K)
                            (@instDistribOfSemiring
                              (@HasQuotient.Quotient S
                                (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Ideal.instHasQuotient_1 S inst_1) K)
                              (@Ideal.Quotient.semiring S inst_1 K))))
                      (@HasQuotient.Quotient M
                        (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                        (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                              (@IsScalarTower.left R M
                                (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@DistribMulAction.toMulAction R M
                                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                  (@Module.toDistribMulAction R M
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                          (@Ideal.map S R
                            (@RingHom S R
                              (@Semiring.toNonAssocSemiring S
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.instFunLike S R
                              (@Semiring.toNonAssocSemiring S
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            s K)
                          (@Top.top
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                      (Fin c →
                        @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Ideal.instHasQuotient_1 S inst_1) K)
                      (@AddEquiv.instEquivLike
                        (@HasQuotient.Quotient M
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                          (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                (@IsScalarTower.left R M
                                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@DistribMulAction.toMulAction R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                    (@Module.toDistribMulAction R M
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                            (@Ideal.map S R
                              (@RingHom S R
                                (@Semiring.toNonAssocSemiring S
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.instFunLike S R
                                (@Semiring.toNonAssocSemiring S
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              s K)
                            (@Top.top
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                        (Fin c →
                          @HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) K)
                        (@AddCommMagma.toAdd
                          (@HasQuotient.Quotient M
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                            (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                  (@IsScalarTower.left R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@DistribMulAction.toMulAction R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                      (@Module.toDistribMulAction R M
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                              (@Ideal.map S R
                                (@RingHom S R
                                  (@Semiring.toNonAssocSemiring S
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.instFunLike S R
                                  (@Semiring.toNonAssocSemiring S
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                s K)
                              (@Top.top
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                          (@AddCommSemigroup.toAddCommMagma
                            (@HasQuotient.Quotient M
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                              (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                    (@IsScalarTower.left R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@DistribMulAction.toMulAction R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                        (@Module.toDistribMulAction R M
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                (@Ideal.map S R
                                  (@RingHom S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.instFunLike S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  s K)
                                (@Top.top
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                            (@AddCommMonoid.toAddCommSemigroup
                              (@HasQuotient.Quotient M
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                                (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      M (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                      (@IsScalarTower.left R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@DistribMulAction.toMulAction R M
                                          (@Semiring.toMonoid R
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                          (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                          (@Module.toDistribMulAction R M
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                  (@Ideal.map S R
                                    (@RingHom S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@RingHom.instFunLike S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    s K)
                                  (@Top.top
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                              (@Submodule.Quotient.addCommMonoid R M (@CommRing.toRing R inst) inst_2 inst_3
                                (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      M (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                      (@IsScalarTower.left R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@DistribMulAction.toMulAction R M
                                          (@Semiring.toMonoid R
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                          (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                          (@Module.toDistribMulAction R M
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                  (@Ideal.map S R
                                    (@RingHom S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@RingHom.instFunLike S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    s K)
                                  (@Top.top
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))))
                        (@Pi.instAdd (Fin c)
                          (fun (a : Fin c) ↦
                            @HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) K)
                          fun (i : Fin c) ↦
                          @Distrib.toAdd
                            (@HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) K)
                            (@instDistribOfSemiring
                              (@HasQuotient.Quotient S
                                (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Ideal.instHasQuotient_1 S inst_1) K)
                              (@Ideal.Quotient.semiring S inst_1 K)))))
                    e'
                    (@HSMul.hSMul R
                      (@HasQuotient.Quotient M
                        (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                        (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                              (@IsScalarTower.left R M
                                (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@DistribMulAction.toMulAction R M
                                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                  (@Module.toDistribMulAction R M
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                          (@Ideal.map S R
                            (@RingHom S R
                              (@Semiring.toNonAssocSemiring S
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.instFunLike S R
                              (@Semiring.toNonAssocSemiring S
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            s K)
                          (@Top.top
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                      (@HasQuotient.Quotient M
                        (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                        (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                              (@IsScalarTower.left R M
                                (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@DistribMulAction.toMulAction R M
                                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                  (@Module.toDistribMulAction R M
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                          (@Ideal.map S R
                            (@RingHom S R
                              (@Semiring.toNonAssocSemiring S
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.instFunLike S R
                              (@Semiring.toNonAssocSemiring S
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            s K)
                          (@Top.top
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                      (@instHSMul R
                        (@HasQuotient.Quotient M
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                          (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                (@IsScalarTower.left R M
                                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@DistribMulAction.toMulAction R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                    (@Module.toDistribMulAction R M
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                            (@Ideal.map S R
                              (@RingHom S R
                                (@Semiring.toNonAssocSemiring S
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.instFunLike S R
                                (@Semiring.toNonAssocSemiring S
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              s K)
                            (@Top.top
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                        (@Submodule.Quotient.instSMul R M (@CommRing.toRing R inst) inst_2 inst_3
                          (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                (@IsScalarTower.left R M
                                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@DistribMulAction.toMulAction R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                    (@Module.toDistribMulAction R M
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                            (@Ideal.map S R
                              (@RingHom S R
                                (@Semiring.toNonAssocSemiring S
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.instFunLike S R
                                (@Semiring.toNonAssocSemiring S
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              s K)
                            (@Top.top
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                      (@DFunLike.coe
                        (@RingHom S R
                          (@Semiring.toNonAssocSemiring S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        S (fun (x : S) ↦ R)
                        (@RingHom.instFunLike S R
                          (@Semiring.toNonAssocSemiring S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        s a)
                      x))
                  (@HSMul.hSMul S
                    (Fin c →
                      @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                        (@Ideal.instHasQuotient_1 S inst_1) K)
                    (Fin c →
                      @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                        (@Ideal.instHasQuotient_1 S inst_1) K)
                    (@instHSMul S
                      (Fin c →
                        @HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Ideal.instHasQuotient_1 S inst_1) K)
                      (@Function.hasSMul (Fin c) S
                        (@HasQuotient.Quotient S (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                          (@Ideal.instHasQuotient_1 S inst_1) K)
                        (@Submodule.Quotient.instSMul S S (@CommRing.toRing S inst_1)
                          (@Ring.toAddCommGroup S (@CommRing.toRing S inst_1))
                          (@Semiring.toModule S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))) K)))
                    a
                    (@DFunLike.coe
                      (@AddEquiv
                        (@HasQuotient.Quotient M
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                          (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                (@IsScalarTower.left R M
                                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@DistribMulAction.toMulAction R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                    (@Module.toDistribMulAction R M
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                            (@Ideal.map S R
                              (@RingHom S R
                                (@Semiring.toNonAssocSemiring S
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.instFunLike S R
                                (@Semiring.toNonAssocSemiring S
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              s K)
                            (@Top.top
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                        (Fin c →
                          @HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) K)
                        (@AddCommMagma.toAdd
                          (@HasQuotient.Quotient M
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                            (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                  (@IsScalarTower.left R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@DistribMulAction.toMulAction R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                      (@Module.toDistribMulAction R M
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                              (@Ideal.map S R
                                (@RingHom S R
                                  (@Semiring.toNonAssocSemiring S
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.instFunLike S R
                                  (@Semiring.toNonAssocSemiring S
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                s K)
                              (@Top.top
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                          (@AddCommSemigroup.toAddCommMagma
                            (@HasQuotient.Quotient M
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                              (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                    (@IsScalarTower.left R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@DistribMulAction.toMulAction R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                        (@Module.toDistribMulAction R M
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                (@Ideal.map S R
                                  (@RingHom S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.instFunLike S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  s K)
                                (@Top.top
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                            (@AddCommMonoid.toAddCommSemigroup
                              (@HasQuotient.Quotient M
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                                (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      M (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                      (@IsScalarTower.left R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@DistribMulAction.toMulAction R M
                                          (@Semiring.toMonoid R
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                          (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                          (@Module.toDistribMulAction R M
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                  (@Ideal.map S R
                                    (@RingHom S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@RingHom.instFunLike S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    s K)
                                  (@Top.top
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                              (@Submodule.Quotient.addCommMonoid R M (@CommRing.toRing R inst) inst_2 inst_3
                                (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      M (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                      (@IsScalarTower.left R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@DistribMulAction.toMulAction R M
                                          (@Semiring.toMonoid R
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                          (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                          (@Module.toDistribMulAction R M
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                  (@Ideal.map S R
                                    (@RingHom S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@RingHom.instFunLike S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    s K)
                                  (@Top.top
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))))
                        (@Pi.instAdd (Fin c)
                          (fun (a : Fin c) ↦
                            @HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) K)
                          fun (i : Fin c) ↦
                          @Distrib.toAdd
                            (@HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) K)
                            (@instDistribOfSemiring
                              (@HasQuotient.Quotient S
                                (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Ideal.instHasQuotient_1 S inst_1) K)
                              (@Ideal.Quotient.semiring S inst_1 K))))
                      (@HasQuotient.Quotient M
                        (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                        (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                              (@IsScalarTower.left R M
                                (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@DistribMulAction.toMulAction R M
                                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                  (@Module.toDistribMulAction R M
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                          (@Ideal.map S R
                            (@RingHom S R
                              (@Semiring.toNonAssocSemiring S
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.instFunLike S R
                              (@Semiring.toNonAssocSemiring S
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            s K)
                          (@Top.top
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                      (fun
                          (x :
                            @HasQuotient.Quotient M
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                              (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                    (@IsScalarTower.left R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@DistribMulAction.toMulAction R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                        (@Module.toDistribMulAction R M
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                (@Ideal.map S R
                                  (@RingHom S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.instFunLike S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  s K)
                                (@Top.top
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))) ↦
                        Fin c →
                          @HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) K)
                      (@EquivLike.toFunLike
                        (@AddEquiv
                          (@HasQuotient.Quotient M
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                            (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                  (@IsScalarTower.left R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@DistribMulAction.toMulAction R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                      (@Module.toDistribMulAction R M
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                              (@Ideal.map S R
                                (@RingHom S R
                                  (@Semiring.toNonAssocSemiring S
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.instFunLike S R
                                  (@Semiring.toNonAssocSemiring S
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                s K)
                              (@Top.top
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                          (Fin c →
                            @HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) K)
                          (@AddCommMagma.toAdd
                            (@HasQuotient.Quotient M
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                              (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                    (@IsScalarTower.left R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@DistribMulAction.toMulAction R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                        (@Module.toDistribMulAction R M
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                (@Ideal.map S R
                                  (@RingHom S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.instFunLike S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  s K)
                                (@Top.top
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                            (@AddCommSemigroup.toAddCommMagma
                              (@HasQuotient.Quotient M
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                                (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      M (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                      (@IsScalarTower.left R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@DistribMulAction.toMulAction R M
                                          (@Semiring.toMonoid R
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                          (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                          (@Module.toDistribMulAction R M
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                  (@Ideal.map S R
                                    (@RingHom S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@RingHom.instFunLike S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    s K)
                                  (@Top.top
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                              (@AddCommMonoid.toAddCommSemigroup
                                (@HasQuotient.Quotient M
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                                  (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                      (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@Semiring.toModule R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        M (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                        (@IsScalarTower.left R M
                                          (@Semiring.toMonoid R
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                          (@DistribMulAction.toMulAction R M
                                            (@Semiring.toMonoid R
                                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                            (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                            (@Module.toDistribMulAction R M
                                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                    (@Ideal.map S R
                                      (@RingHom S R
                                        (@Semiring.toNonAssocSemiring S
                                          (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                        (@Semiring.toNonAssocSemiring R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@RingHom.instFunLike S R
                                        (@Semiring.toNonAssocSemiring S
                                          (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                        (@Semiring.toNonAssocSemiring R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                      s K)
                                    (@Top.top
                                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                      (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                                (@Submodule.Quotient.addCommMonoid R M (@CommRing.toRing R inst) inst_2 inst_3
                                  (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                      (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@Semiring.toModule R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        M (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                        (@IsScalarTower.left R M
                                          (@Semiring.toMonoid R
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                          (@DistribMulAction.toMulAction R M
                                            (@Semiring.toMonoid R
                                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                            (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                            (@Module.toDistribMulAction R M
                                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                    (@Ideal.map S R
                                      (@RingHom S R
                                        (@Semiring.toNonAssocSemiring S
                                          (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                        (@Semiring.toNonAssocSemiring R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@RingHom.instFunLike S R
                                        (@Semiring.toNonAssocSemiring S
                                          (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                        (@Semiring.toNonAssocSemiring R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                      s K)
                                    (@Top.top
                                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                      (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))))
                          (@Pi.instAdd (Fin c)
                            (fun (a : Fin c) ↦
                              @HasQuotient.Quotient S
                                (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Ideal.instHasQuotient_1 S inst_1) K)
                            fun (i : Fin c) ↦
                            @Distrib.toAdd
                              (@HasQuotient.Quotient S
                                (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Ideal.instHasQuotient_1 S inst_1) K)
                              (@instDistribOfSemiring
                                (@HasQuotient.Quotient S
                                  (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Ideal.instHasQuotient_1 S inst_1) K)
                                (@Ideal.Quotient.semiring S inst_1 K))))
                        (@HasQuotient.Quotient M
                          (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                          (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                (@IsScalarTower.left R M
                                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@DistribMulAction.toMulAction R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                    (@Module.toDistribMulAction R M
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                            (@Ideal.map S R
                              (@RingHom S R
                                (@Semiring.toNonAssocSemiring S
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.instFunLike S R
                                (@Semiring.toNonAssocSemiring S
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              s K)
                            (@Top.top
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                        (Fin c →
                          @HasQuotient.Quotient S
                            (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                            (@Ideal.instHasQuotient_1 S inst_1) K)
                        (@AddEquiv.instEquivLike
                          (@HasQuotient.Quotient M
                            (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                            (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                            (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                  (@IsScalarTower.left R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@DistribMulAction.toMulAction R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                      (@Module.toDistribMulAction R M
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                              (@Ideal.map S R
                                (@RingHom S R
                                  (@Semiring.toNonAssocSemiring S
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.instFunLike S R
                                  (@Semiring.toNonAssocSemiring S
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                s K)
                              (@Top.top
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                          (Fin c →
                            @HasQuotient.Quotient S
                              (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                              (@Ideal.instHasQuotient_1 S inst_1) K)
                          (@AddCommMagma.toAdd
                            (@HasQuotient.Quotient M
                              (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                              (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                              (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) M
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                    (@IsScalarTower.left R M
                                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@DistribMulAction.toMulAction R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                        (@Module.toDistribMulAction R M
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                (@Ideal.map S R
                                  (@RingHom S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.instFunLike S R
                                    (@Semiring.toNonAssocSemiring S
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  s K)
                                (@Top.top
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                            (@AddCommSemigroup.toAddCommMagma
                              (@HasQuotient.Quotient M
                                (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                                (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      M (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                      (@IsScalarTower.left R M
                                        (@Semiring.toMonoid R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        (@DistribMulAction.toMulAction R M
                                          (@Semiring.toMonoid R
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                          (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                          (@Module.toDistribMulAction R M
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                  (@Ideal.map S R
                                    (@RingHom S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@RingHom.instFunLike S R
                                      (@Semiring.toNonAssocSemiring S
                                        (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    s K)
                                  (@Top.top
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                              (@AddCommMonoid.toAddCommSemigroup
                                (@HasQuotient.Quotient M
                                  (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                  (@Submodule.hasQuotient R M (@CommRing.toRing R inst) inst_2 inst_3)
                                  (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                      (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@Semiring.toModule R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        M (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                        (@IsScalarTower.left R M
                                          (@Semiring.toMonoid R
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                          (@DistribMulAction.toMulAction R M
                                            (@Semiring.toMonoid R
                                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                            (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                            (@Module.toDistribMulAction R M
                                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                    (@Ideal.map S R
                                      (@RingHom S R
                                        (@Semiring.toNonAssocSemiring S
                                          (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                        (@Semiring.toNonAssocSemiring R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@RingHom.instFunLike S R
                                        (@Semiring.toNonAssocSemiring S
                                          (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                        (@Semiring.toNonAssocSemiring R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                      s K)
                                    (@Top.top
                                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                      (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))
                                (@Submodule.Quotient.addCommMonoid R M (@CommRing.toRing R inst) inst_2 inst_3
                                  (@HSMul.hSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                    (@instHSMul (@Ideal R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                      (@Submodule.instSMul R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@Semiring.toModule R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                        M (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                                        (@IsScalarTower.left R M
                                          (@Semiring.toMonoid R
                                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                          (@DistribMulAction.toMulAction R M
                                            (@Semiring.toMonoid R
                                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                            (@AddCommMonoid.toAddMonoid M (@AddCommGroup.toAddCommMonoid M inst_2))
                                            (@Module.toDistribMulAction R M
                                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                                    (@Ideal.map S R
                                      (@RingHom S R
                                        (@Semiring.toNonAssocSemiring S
                                          (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                        (@Semiring.toNonAssocSemiring R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                      (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1))
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@RingHom.instFunLike S R
                                        (@Semiring.toNonAssocSemiring S
                                          (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                        (@Semiring.toNonAssocSemiring R
                                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                      s K)
                                    (@Top.top
                                      (@Submodule R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                                      (@Submodule.instTop R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))))
                          (@Pi.instAdd (Fin c)
                            (fun (a : Fin c) ↦
                              @HasQuotient.Quotient S
                                (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Ideal.instHasQuotient_1 S inst_1) K)
                            fun (i : Fin c) ↦
                            @Distrib.toAdd
                              (@HasQuotient.Quotient S
                                (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                (@Ideal.instHasQuotient_1 S inst_1) K)
                              (@instDistribOfSemiring
                                (@HasQuotient.Quotient S
                                  (@Ideal S (@CommSemiring.toSemiring S (@CommRing.toCommSemiring S inst_1)))
                                  (@Ideal.instHasQuotient_1 S inst_1) K)
                                (@Ideal.Quotient.semiring S inst_1 K)))))
                      e' x)) := by sorry
