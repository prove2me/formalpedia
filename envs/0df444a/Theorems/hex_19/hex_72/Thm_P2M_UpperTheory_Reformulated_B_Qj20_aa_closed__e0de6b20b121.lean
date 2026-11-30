-- Prove2me | Theorems.hex_19.hex_72.Thm_P2M_UpperTheory_Reformulated_B_Qj20_aa_closed__e0de6b20b121
-- name    : P2M_UpperTheory_Reformulated_B_Qj20_aa_closed__e0de6b20b121
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:28:14.150286+00:00
-- url     : https://prove2.me/theorems/19724640-281a-5695-b219-331b0387a8d2
-- title:
--   P2 M Upper Theory Reformulated B Qj20 aa closed  e0de6b20b121: P2 M Upper Theory Reformulated B Qj20 aa closed  e0de6b20b121
-- statement:
--   The P2 M Upper Theory Reformulated B Qj20 aa closed  e0de6b20b121 construction uses the P2 M Upper Theory Reformulated B Qj20 aa closed  e0de6b20b121 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ContDiffHerm.lean#L1557-L1727
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ContDiffHerm.lean#L1557-L1727

import Mathlib
import Definitions.hex_3a.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ContDiffHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Qj20_aa_closed__e0de6b20b121.{u_1} :
    ∀ {k r : Nat} {E : Type u_1} [inst : NormedAddCommGroup E]
      [inst_1 : @NormedSpace Complex E Complex.instNormedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)]
      (P : (UpperTheory.Reformulated.B.Qj20.Mat k r → E) → Prop),
      (∀ (X : UpperTheory.Reformulated.B.Qj20.Mat k r) (f : UpperTheory.Reformulated.B.Qj20.Mat k r → E),
          UpperTheory.Reformulated.B.Qj20.inLie k r X →
            P f →
              P
                (@UpperTheory.Reformulated.B.Qj20.RdV
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  E inst inst_1 X f)) →
        (∀ (f₁ f₂ : UpperTheory.Reformulated.B.Qj20.Mat k r → E),
            P f₁ →
              P f₂ →
                P fun (x : UpperTheory.Reformulated.B.Qj20.Mat k r) ↦
                  @HAdd.hAdd E E E
                    (@instHAdd E
                      (@AddCommMagma.toAdd E
                        (@AddCommSemigroup.toAddCommMagma E
                          (@AddCommMonoid.toAddCommSemigroup E
                            (@AddCommGroup.toAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst))))))
                    (f₁ x) (f₂ x)) →
          (∀ (φ : UpperTheory.Reformulated.B.Qj20.Mat k r → Complex),
              @ContDiff Real (@DenselyNormedField.toNontriviallyNormedField Real Real.denselyNormedField)
                  (UpperTheory.Reformulated.B.Qj20.Mat k r)
                  (@Matrix.normedAddCommGroup
                    (Fin
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (Fin
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    Complex
                    (Fin.fintype
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (Fin.fintype
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    Complex.instNormedAddCommGroup)
                  (@Matrix.normedSpace Real
                    (Fin
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (Fin
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    Complex
                    (Fin.fintype
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (Fin.fintype
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (@NontriviallyNormedField.toNormedField Real
                      (@DenselyNormedField.toNontriviallyNormedField Real Real.denselyNormedField))
                    (@NormedAddCommGroup.toSeminormedAddCommGroup Complex Complex.instNormedAddCommGroup)
                    (@InnerProductSpace.toNormedSpace Real Complex Real.instRCLike
                      (@NormedAddCommGroup.toSeminormedAddCommGroup Complex Complex.instNormedAddCommGroup)
                      instInnerProductSpaceRealComplex))
                  Complex Complex.instNormedAddCommGroup
                  (@InnerProductSpace.toNormedSpace Real Complex Real.instRCLike
                    (@NormedAddCommGroup.toSeminormedAddCommGroup Complex Complex.instNormedAddCommGroup)
                    instInnerProductSpaceRealComplex)
                  (@WithTop.some ENat (@Top.top ENat instTopENat)) φ →
                ∀ (f : UpperTheory.Reformulated.B.Qj20.Mat k r → E),
                  P f →
                    P fun (x : UpperTheory.Reformulated.B.Qj20.Mat k r) ↦
                      @HSMul.hSMul Complex E E
                        (@instHSMul Complex E
                          (@SMulZeroClass.toSMul Complex E
                            (@AddZero.toZero E
                              (@AddZeroClass.toAddZero E
                                (@AddMonoid.toAddZeroClass E
                                  (@SubNegMonoid.toAddMonoid E
                                    (@AddGroup.toSubNegMonoid E
                                      (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst)))))))
                            (@DistribSMul.toSMulZeroClass Complex E
                              (@AddMonoid.toAddZeroClass E
                                (@SubNegMonoid.toAddMonoid E
                                  (@AddGroup.toSubNegMonoid E
                                    (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst)))))
                              (@DistribMulAction.toDistribSMul Complex E (@Semiring.toMonoid Complex Complex.instSemiring)
                                (@SubNegMonoid.toAddMonoid E
                                  (@AddGroup.toSubNegMonoid E
                                    (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst))))
                                (@Module.toDistribMulAction Complex E Complex.instSemiring
                                  (@AddCommGroup.toAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst))
                                  (@NormedSpace.toModule Complex E Complex.instNormedField
                                    (@NormedAddCommGroup.toSeminormedAddCommGroup E inst) inst_1))))))
                        (φ x) (f x)) →
            (P fun (x : UpperTheory.Reformulated.B.Qj20.Mat k r) ↦
                @OfNat.ofNat E (nat_lit 0)
                  (@Zero.toOfNat0 E
                    (@NegZeroClass.toZero E
                      (@SubNegZeroMonoid.toNegZeroClass E
                        (@SubtractionMonoid.toSubNegZeroMonoid E
                          (@SubtractionCommMonoid.toSubtractionMonoid E
                            (@AddCommGroup.toDivisionAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst)))))))) →
              ∀ (m : Nat) (hm : @LE.le Nat instLENat m r) (u : Complex) (f : UpperTheory.Reformulated.B.Qj20.Mat k r → E),
                P f → P (@UpperTheory.Reformulated.B.Qj20.AAop E inst inst_1 k r m hm u f) := by sorry

alias «UpperTheory».«Reformulated».«B».«Qj20».«aa_closed».«» := P2M_UpperTheory_Reformulated_B_Qj20_aa_closed__e0de6b20b121
