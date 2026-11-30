-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.torus_invariant_of_teichmuller
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:50:42.820656+00:00
-- url     : https://prove2.me/submissions/52550bc2-9f04-4bad-bd75-f9dc3176ed87

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
import Theorems.hex_20.hex_78.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_coeff_subst_scale
import Theorems.hex_39.hex_11.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_lw_twist
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
namespace Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
theorem _root_.solution (l d : ℕ) [Fact l.Prime] [NeZero d] (be : MvPowerSeries (ZMod d) ℂ_[l]) (ζ : ℂ_[l])
    (hζ : IsPrimitiveRoot ζ (l ^ d - 1)) (h : product_zeroth_first_parts.B2 l d be) : MvPowerSeries.subst (torus l ζ) be = be := by
  ext m
  have e : (torus l ζ : ZMod d → MvPowerSeries (ZMod d) ℂ_[l]) =
      fun s => MvPowerSeries.C (ζ ^ lw l s) * MvPowerSeries.X s := rfl
  rw [e, coeff_subst_scale]
  have h1 := h ζ hζ.pow_eq_one m
  rw [mul_comm]
  convert h1 using 2
  unfold Finsupp.prod
  exact Finset.prod_congr rfl (fun s _ => by show (ζ ^ lw l s) ^ m s = product_zeroth_first_parts.twist l d ζ s ^ m s; rw [lw_twist])
end Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
