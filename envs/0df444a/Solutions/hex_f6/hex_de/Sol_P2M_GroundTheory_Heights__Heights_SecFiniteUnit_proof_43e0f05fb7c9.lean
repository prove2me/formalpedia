-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SecFiniteUnit_proof_43e0f05fb7c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:24:05.961043+00:00
-- url     : https://prove2.me/submissions/d7cc024b-4ab6-4782-bf14-f300e7515ab5

import Mathlib
import Definitions.hex_b8.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSecFiniteUnit
import Definitions.hex_c6.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_AssemblyPartial
import Definitions.hex_73.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSecFiniteUnit
import Theorems.hex_32.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_SecFiniteUnit_coord_integral_6856479499b7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Vertical
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace SecFiniteUnit
theorem _root_.solution : SecFiniteUnit.Statement := by
  intro k R _ _ _ n e δ Q g y hg hδ hu
  set Q' := Q.map (MvPolynomial.map (algebraMap k R))
  have htop : Algebra.adjoin R (Set.range (secCoord Q' y)) = ⊤ := by
    have h : Set.range (secCoord Q' y) = Ideal.Quotient.mkₐ R (secIdeal Q' y) '' Set.range X := by
      rw [← Set.range_comp]; rfl
    rw [h, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top]
    exact (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective R _)
  have hfg := fg_adjoin_of_finite (Set.finite_range (secCoord Q' y))
    (by rintro _ ⟨m, rfl⟩; exact SecFiniteUnit.coord_integral Q g y hg hδ hu m)
  rw [htop, Algebra.top_toSubmodule] at hfg
  exact ⟨hfg⟩
end SecFiniteUnit
end GroundTheory.Heights₂.Heights
