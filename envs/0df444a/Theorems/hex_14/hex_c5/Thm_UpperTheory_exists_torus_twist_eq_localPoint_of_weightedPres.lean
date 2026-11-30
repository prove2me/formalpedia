-- Prove2me | Theorems.hex_14.hex_c5.Thm_UpperTheory_exists_torus_twist_eq_localPoint_of_weightedPres
-- name    : UpperTheory.exists_torus_twist_eq_localPoint_of_weightedPres
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:45:49.917813+00:00
-- url     : https://prove2.me/theorems/14c5fafa-5d4c-533b-80cb-08d7781f0d5d
-- title:
--   Upper Theory: exists torus twist eq local Point of weighted Pres
-- statement:
--   The Upper Theory construction uses the exists torus twist eq local Point of weighted Pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsTorusTwistEqLocalPointOfWeightedPres.lean#L95-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsTorusTwistEqLocalPointOfWeightedPres.lean#L95-L137

import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
import Definitions.hex_33.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PointsFinite
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_b9.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsTorusTwistEqLocalPointOfWeightedPres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.U3.Mop
set_option maxHeartbeats 1000000

theorem UpperTheory.exists_torus_twist_eq_localPoint_of_weightedPres :
    ∀ {l : ℕ} [Fact l.Prime] {c : Coef l} {R S : Type} [CommRing R] [Algebra c.O R] [IsCO c.O R] [CommRing S] [Algebra c.O S] [IsCO c.O S]
          (W : WPres c.O ℤ R) (h : W.HasOrigin) (qh : R →ₐ[c.O] S), Function.Surjective qh → ∀ {κ : Type} (g : κ → W.A) (w : κ → ℤ), (∀ i, g i ∈ W.gr (w i)) →
          RingHom.ker qh = Ideal.span (Set.range fun i => (g i : R)) → M2 W.gr (Ideal.span (Set.range g)) →
          ∀ ξ : W.A →ₐ[c.O] PadicAlgCl l, OnS (Ideal.span (Set.range g)) ξ →
            ∃ (t : (PadicAlgCl l)ˣ) (f : S →ₐ[c.O] PadicAlgCl l), IsLocPt f ∧ act W.gr (tz t) ξ = f.comp (qh.comp W.A.val) := by sorry
