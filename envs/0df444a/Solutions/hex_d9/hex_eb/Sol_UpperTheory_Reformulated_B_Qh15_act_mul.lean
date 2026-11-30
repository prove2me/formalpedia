-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Qh15.act_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:35:31.856111+00:00
-- url     : https://prove2.me/submissions/21e44fde-c2f1-4a6d-8e3c-71d9237deed0

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_1c.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreExtra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qh15
theorem _root_.solution :
    ∀ {G : Type} [inst : Group G] {Qp K₀ K : Type} [inst_1 : Field Qp] [inst_2 : Field K₀] [inst_3 : Field K]
      [inst_4 :
        @Algebra Qp K₀ (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
          (@DivisionSemiring.toSemiring K₀ (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_2)))]
      [inst_5 :
        @Algebra Qp K (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
          (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_3)))]
      [inst_6 :
        @Algebra K₀ K (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_2))
          (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_3)))]
      [inst_7 :
        @IsScalarTower Qp K₀ K
          (@Algebra.toSMul Qp K₀ (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
            (@DivisionSemiring.toSemiring K₀ (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_2))) inst_4)
          (@Algebra.toSMul K₀ K (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_2))
            (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_3))) inst_6)
          (@Algebra.toSMul Qp K (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
            (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_3))) inst_5)]
      {B BdR : Type} [inst_8 : CommRing B] [inst_9 : CommRing BdR]
      [inst_10 :
        @Algebra Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
          (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8))]
      [inst_11 :
        @Algebra K₀ B (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_2))
          (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8))]
      [inst_12 :
        @IsScalarTower Qp K₀ B
          (@Algebra.toSMul Qp K₀ (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
            (@DivisionSemiring.toSemiring K₀ (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_2))) inst_4)
          (@Algebra.toSMul K₀ B (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_2))
            (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_11)
          (@Algebra.toSMul Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
            (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)]
      [inst_13 :
        @Algebra Qp BdR (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
          (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_9))]
      [inst_14 :
        @Algebra K₀ BdR (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_2))
          (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_9))]
      [inst_15 :
        @Algebra K BdR (@Semifield.toCommSemiring K (@Field.toSemifield K inst_3))
          (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_9))]
      [inst_16 :
        @IsScalarTower Qp K BdR
          (@Algebra.toSMul Qp K (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
            (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_3))) inst_5)
          (@Algebra.toSMul K BdR (@Semifield.toCommSemiring K (@Field.toSemifield K inst_3))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_9)) inst_15)
          (@Algebra.toSMul Qp BdR (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_9)) inst_13)]
      [inst_17 :
        @IsScalarTower K₀ K BdR
          (@Algebra.toSMul K₀ K (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_2))
            (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_3))) inst_6)
          (@Algebra.toSMul K BdR (@Semifield.toCommSemiring K (@Field.toSemifield K inst_3))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_9)) inst_15)
          (@Algebra.toSMul K₀ BdR (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_2))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_9)) inst_14)]
      [inst_18 :
        @IsScalarTower Qp K₀ BdR
          (@Algebra.toSMul Qp K₀ (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
            (@DivisionSemiring.toSemiring K₀ (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_2))) inst_4)
          (@Algebra.toSMul K₀ BdR (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_2))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_9)) inst_14)
          (@Algebra.toSMul Qp BdR (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_9)) inst_13)]
      (PD :
        @Formalism.WeaklyAdmissibleFiltrations.PeriodData G inst Qp K₀ K inst_1 inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 B BdR inst_8 inst_9 inst_10
          inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18)
      {E : Type} [inst_19 : Field E]
      [inst_20 :
        @Algebra Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
          (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))]
      (κ :
        @MonoidHom G
          (@Units E
            (@Semiring.toMonoid E
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))))
          (@MulOneClass.toMulOne G (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
          (@MulOneClass.toMulOne
            (@Units E
              (@Semiring.toMonoid E
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))))
            (@Units.instMulOneClass E
              (@Semiring.toMonoid E
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))))))
      (g : G)
      (x y :
        @TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
          (@Semiring.toAddCommMonoid E
            (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))))
          (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
          (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
            (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
          (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
            (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)),
      @Eq
        (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
          (@AddCommGroup.toAddCommMonoid E
            (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
          (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
          (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
            (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
          (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
            (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
        (@HMul.hMul
          (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
            (@AddCommGroup.toAddCommMonoid E
              (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
            (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
            (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
            (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
          (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
            (@AddCommGroup.toAddCommMonoid E
              (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
            (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
            (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
            (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
          (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
            (@AddCommGroup.toAddCommMonoid E
              (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
            (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
            (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
            (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
          (@instHMul
            (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (@Algebra.TensorProduct.instMul Qp E B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring E
                (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing E
                  (@NonUnitalCommRing.toNonUnitalNonAssocCommRing E
                    (@CommRing.toNonUnitalCommRing E (@Field.toCommRing E inst_19)))))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.to_smulCommClass Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring B
                (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing B
                  (@NonUnitalCommRing.toNonUnitalNonAssocCommRing B (@CommRing.toNonUnitalCommRing B inst_8))))
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
              (@Algebra.to_smulCommClass Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
              (@IsScalarTower.right Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)))
          (@DFunLike.coe
            (@LinearMap E E
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
              (@RingHom.id E
                (@Semiring.toNonAssocSemiring E
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))))
              (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@TensorProduct.addCommMonoid Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@TensorProduct.addCommMonoid Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@TensorProduct.leftModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Semiring.toModule E
                  (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
                (@IsScalarTower.to_smulCommClass Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20
                  E
                  (@AddCommGroup.toAddCommMonoid E
                    (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                  (@Semiring.toModule E
                    (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                  (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)
                  (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)))
              (@TensorProduct.leftModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Semiring.toModule E
                  (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
                (@IsScalarTower.to_smulCommClass Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20
                  E
                  (@AddCommGroup.toAddCommMonoid E
                    (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                  (@Semiring.toModule E
                    (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                  (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)
                  (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20))))
            (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (fun
                (x :
                  @TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                    (@AddCommGroup.toAddCommMonoid E
                      (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                    (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                    (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                      (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                      inst_20)
                    (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                      (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)) ↦
              @TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (@LinearMap.instFunLike E E
              (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
              (@TensorProduct.addCommMonoid Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@TensorProduct.addCommMonoid Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@TensorProduct.leftModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Semiring.toModule E
                  (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
                (@IsScalarTower.to_smulCommClass Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20
                  E
                  (@AddCommGroup.toAddCommMonoid E
                    (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                  (@Semiring.toModule E
                    (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                  (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)
                  (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)))
              (@TensorProduct.leftModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Semiring.toModule E
                  (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
                (@IsScalarTower.to_smulCommClass Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20
                  E
                  (@AddCommGroup.toAddCommMonoid E
                    (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                  (@Semiring.toModule E
                    (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                  (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)
                  (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)))
              (@RingHom.id E
                (@Semiring.toNonAssocSemiring E
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))))))
            (@Formalism.WeaklyAdmissibleFiltrations.actVB G inst Qp K₀ K inst_1 inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 B BdR inst_8 inst_9 inst_10
              inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 PD E inst_19 inst_20 E
              (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19)))
              (@Semiring.toModule E (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@UpperTheory.Reformulated.B.Qh15.chRep G E inst (@Field.toCommRing E inst_19) κ) g)
            x)
          (@DFunLike.coe
            (@LinearMap E E
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
              (@RingHom.id E
                (@Semiring.toNonAssocSemiring E
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))))
              (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@TensorProduct.addCommMonoid Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@TensorProduct.addCommMonoid Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@TensorProduct.leftModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Semiring.toModule E
                  (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
                (@IsScalarTower.to_smulCommClass Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20
                  E
                  (@AddCommGroup.toAddCommMonoid E
                    (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                  (@Semiring.toModule E
                    (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                  (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)
                  (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)))
              (@TensorProduct.leftModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Semiring.toModule E
                  (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
                (@IsScalarTower.to_smulCommClass Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20
                  E
                  (@AddCommGroup.toAddCommMonoid E
                    (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                  (@Semiring.toModule E
                    (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                  (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)
                  (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20))))
            (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (fun
                (x :
                  @TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                    (@AddCommGroup.toAddCommMonoid E
                      (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                    (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                    (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                      (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                      inst_20)
                    (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                      (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)) ↦
              @TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (@LinearMap.instFunLike E E
              (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
              (@TensorProduct.addCommMonoid Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@TensorProduct.addCommMonoid Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@TensorProduct.leftModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Semiring.toModule E
                  (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
                (@IsScalarTower.to_smulCommClass Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20
                  E
                  (@AddCommGroup.toAddCommMonoid E
                    (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                  (@Semiring.toModule E
                    (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                  (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)
                  (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)))
              (@TensorProduct.leftModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) E B
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Semiring.toModule E
                  (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
                (@IsScalarTower.to_smulCommClass Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20
                  E
                  (@AddCommGroup.toAddCommMonoid E
                    (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                  (@Semiring.toModule E
                    (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                  (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)
                  (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)))
              (@RingHom.id E
                (@Semiring.toNonAssocSemiring E
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))))))
            (@Formalism.WeaklyAdmissibleFiltrations.actVB G inst Qp K₀ K inst_1 inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 B BdR inst_8 inst_9 inst_10
              inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 PD E inst_19 inst_20 E
              (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19)))
              (@Semiring.toModule E (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@UpperTheory.Reformulated.B.Qh15.chRep G E inst (@Field.toCommRing E inst_19)
                (@Inv.inv
                  (@MonoidHom G
                    (@Units E
                      (@Semiring.toMonoid E
                        (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19)))))
                    (@MulOneClass.toMulOne G
                      (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
                    (@MulOneClass.toMulOne
                      (@Units E
                        (@Semiring.toMonoid E
                          (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19)))))
                      (@Units.instMulOneClass E
                        (@Semiring.toMonoid E
                          (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19)))))))
                  (@MonoidHom.instInv G
                    (@Units E
                      (@Semiring.toMonoid E
                        (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19)))))
                    (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst)))
                    (@Units.instCommGroupUnits E (@CommRing.toCommMonoid E (@Field.toCommRing E inst_19))))
                  κ))
              g)
            y))
        (@DFunLike.coe
          (@LinearMap E E (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
            (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
            (@RingHom.id E
              (@Semiring.toNonAssocSemiring E
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))))
            (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (@TensorProduct.addCommMonoid Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (@TensorProduct.addCommMonoid Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (@TensorProduct.leftModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Semiring.toModule E (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
              (@IsScalarTower.to_smulCommClass Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20 E
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toModule E
                  (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                  inst_20)))
            (@TensorProduct.leftModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Semiring.toModule E (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
              (@IsScalarTower.to_smulCommClass Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20 E
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toModule E
                  (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                  inst_20))))
          (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
            (@AddCommGroup.toAddCommMonoid E
              (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
            (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
            (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
            (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
          (fun
              (x :
                @TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                  (@AddCommGroup.toAddCommMonoid E
                    (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                  (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                  (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                    inst_20)
                  (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                    (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)) ↦
            @TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
          (@LinearMap.instFunLike E E
            (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
            (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
            (@TensorProduct.addCommMonoid Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (@TensorProduct.addCommMonoid Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (@TensorProduct.leftModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Semiring.toModule E (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
              (@IsScalarTower.to_smulCommClass Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20 E
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toModule E
                  (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                  inst_20)))
            (@TensorProduct.leftModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) E B
              (@AddCommGroup.toAddCommMonoid E
                (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Semiring.toModule E (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
              (@IsScalarTower.to_smulCommClass Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20 E
                (@AddCommGroup.toAddCommMonoid E
                  (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19))))
                (@Semiring.toModule E
                  (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))
                  inst_20)))
            (@RingHom.id E
              (@Semiring.toNonAssocSemiring E
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))))))
          (@Formalism.WeaklyAdmissibleFiltrations.actVB G inst Qp K₀ K inst_1 inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 B BdR inst_8 inst_9 inst_10
            inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 PD E inst_19 inst_20 E
            (@Ring.toAddCommGroup E (@DivisionRing.toRing E (@Field.toDivisionRing E inst_19)))
            (@Semiring.toModule E (@CommSemiring.toSemiring E (@CommRing.toCommSemiring E (@Field.toCommRing E inst_19))))
            (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
            (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
              (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
            (@UpperTheory.Reformulated.B.Qh15.chRep G E inst (@Field.toCommRing E inst_19)
              (@OfNat.ofNat
                (@MonoidHom G
                  (@Units E
                    (@Semiring.toMonoid E
                      (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))))
                  (@MulOneClass.toMulOne G
                    (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
                  (@MulOneClass.toMulOne
                    (@Units E
                      (@Semiring.toMonoid E
                        (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))))
                    (@Units.instMulOneClass E
                      (@Semiring.toMonoid E
                        (@DivisionSemiring.toSemiring E
                          (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))))))
                (nat_lit 1)
                (@One.toOfNat1
                  (@MonoidHom G
                    (@Units E
                      (@Semiring.toMonoid E
                        (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))))
                    (@MulOneClass.toMulOne G
                      (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
                    (@MulOneClass.toMulOne
                      (@Units E
                        (@Semiring.toMonoid E
                          (@DivisionSemiring.toSemiring E
                            (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))))
                      (@Units.instMulOneClass E
                        (@Semiring.toMonoid E
                          (@DivisionSemiring.toSemiring E
                            (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))))))
                  (@instOneMonoidHom G
                    (@Units E
                      (@Semiring.toMonoid E
                        (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))))
                    (@MulOneClass.toMulOne G
                      (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
                    (@Units.instMulOneClass E
                      (@Semiring.toMonoid E
                        (@DivisionSemiring.toSemiring E
                          (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19)))))))))
            g)
          (@HMul.hMul
            (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@Semiring.toAddCommMonoid E
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@Semiring.toAddCommMonoid E
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
              (@Semiring.toAddCommMonoid E
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))))
              (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
              (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
              (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
            (@instHMul
              (@TensorProduct Qp (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1)) E B
                (@Semiring.toAddCommMonoid E
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))))
                (@Semiring.toAddCommMonoid B (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10))
              (@Algebra.TensorProduct.instMul Qp E B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring E
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing E
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing E
                      (@CommRing.toNonUnitalCommRing E (@Field.toCommRing E inst_19)))))
                (@Algebra.toModule Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@Algebra.to_smulCommClass Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@IsScalarTower.right Qp E (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@DivisionSemiring.toSemiring E (@Semifield.toDivisionSemiring E (@Field.toSemifield E inst_19))) inst_20)
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring B
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing B
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing B (@CommRing.toNonUnitalCommRing B inst_8))))
                (@Algebra.toModule Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
                (@Algebra.to_smulCommClass Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)
                (@IsScalarTower.right Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_1))
                  (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_8)) inst_10)))
            x y)) := by
  intro G _ Qp K₀ K _ _ _ _ _ _ _ B BdR _ _ _ _ _ _ _ _ _ _ _ PD E _ _ κ g x y
  have hch : ∀ (μ : G →* Eˣ) (a : E), UpperTheory.Reformulated.B.Qh15.chRep μ g a = (μ g : E) * a :=
    fun μ a => rfl
  have hact : ∀ (μ : G →* Eˣ) (a : E) (b : B),
      Formalism.WeaklyAdmissibleFiltrations.actVB PD (UpperTheory.Reformulated.B.Qh15.chRep μ) g (a ⊗ₜ[Qp] b) =
        ((μ g : E) * a) ⊗ₜ[Qp] PD.actB g b := by
    intro μ a b
    rw [← hch]
    rfl
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | add y₁ y₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | tmul c d =>
      have hu : (κ g : E) * a * ((κ⁻¹ g : E) * c) = ((1 : G →* Eˣ) g : E) * (a * c) := by
        rw [mul_mul_mul_comm, ← Units.val_mul, MonoidHom.inv_apply, mul_inv_cancel,
          MonoidHom.one_apply]
      rw [Algebra.TensorProduct.tmul_mul_tmul, hact, hact, hact,
        Algebra.TensorProduct.tmul_mul_tmul, hu, map_mul]
end UpperTheory.Reformulated.B.Qh15
