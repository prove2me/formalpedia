-- Prove2me | Theorems.hex_08.hex_2b.Thm_UpperTheory_Reformulated_B_GenericMap_main
-- name    : UpperTheory.Reformulated.B.GenericMap.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:36.330512+00:00
-- url     : https://prove2.me/theorems/082b7038-dcc8-4483-8ce5-10d0639926d3
-- title:
--   Generic Map: main
-- statement:
--   The Generic Map construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/GenericMap.lean#L428-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/GenericMap.lean#L428-L451

import Mathlib
import Definitions.hex_50.hex_e0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GenericMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.GenericMap.main :
    ∀ {X : AlgebraicGeometry.Scheme} {Ω : Type} [inst : Field Ω]
      {ξ :
        @Quiver.Hom AlgebraicGeometry.Scheme
          (@CategoryTheory.ReflQuiver.toQuiver AlgebraicGeometry.Scheme
            (@CategoryTheory.catToReflQuiver AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.instCategory))
          (AlgebraicGeometry.Spec (@CommRingCat.of Ω (@Field.toCommRing Ω inst))) X}
      {q : @UpperTheory.Reformulated.B.GenericMap.Cpt X Ω inst ξ},
      @UpperTheory.Reformulated.B.GenericMap.Char0 X Ω inst ξ q →
        ∀ (n : Nat),
          @Ne Nat n (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) →
            @UpperTheory.Reformulated.B.GenericMap.unitAt X Ω inst ξ q
              (@Nat.cast Ω
                (@AddMonoidWithOne.toNatCast Ω
                  (@AddGroupWithOne.toAddMonoidWithOne Ω
                    (@Ring.toAddGroupWithOne Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst)))))
                n) := by sorry
