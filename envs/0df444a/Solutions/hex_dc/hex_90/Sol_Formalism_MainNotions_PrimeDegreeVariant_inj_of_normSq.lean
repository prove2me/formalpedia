-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.inj_of_normSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:04:36.776388+00:00
-- url     : https://prove2.me/submissions/2cdff3ed-7fae-410f-8875-b5351e5c3dac

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (H : Subgroup (G0g D.nd)) (a : V →ₗ[ℂ] W) (h : ∀ x, ‖a x‖ ^ 2 = (Nat.card H : ℝ) * ‖x‖ ^ 2) :
    Function.Injective a := by
  refine (injective_iff_map_eq_zero a).mpr fun x hx => ?_
  have hc : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have h1 := h x
  rw [hx, norm_zero] at h1
  have h2 : (Nat.card H : ℝ) * ‖x‖ ^ 2 = 0 := by rw [← h1]; norm_num
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hc.ne'
  · exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h3)
end Formalism.MainNotions.PrimeDegreeVariant
