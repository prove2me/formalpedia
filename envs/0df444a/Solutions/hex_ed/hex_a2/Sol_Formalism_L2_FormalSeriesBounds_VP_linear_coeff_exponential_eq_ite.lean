-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.linear_coeff_exponential_eq_ite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:30:00.464078+00:00
-- url     : https://prove2.me/submissions/1c8eefa8-f77e-4325-9716-03f215265c53

import Definitions.hex_18.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffSubstChainRule
import Definitions.hex_a2.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
import Theorems.hex_2d.hex_f8.Thm_Formalism_L2_FormalSeriesBounds_VP_linear_coeff_logarithm_eq_ite
import Theorems.hex_b9.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_e
import Theorems.hex_dd.hex_ba.Thm_Formalism_L2_FormalSeriesBounds_VP_lgex
import Theorems.hex_25.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VP_linear_coeff_X_eq_ite
import Theorems.hex_d9.hex_74.Thm_Formalism_L2_FormalSeriesBounds_VP_linear_coeff_subst_chain_rule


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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
variable (Y : FBChart C V O dd)
variable {ε : Pt C 1 dd} (hε : ∀ i, MvPowerSeries.constantCoeff (ε i) = 0)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (m j : Fin dd) : lin1 (e Y m) j = if m = j then 1 else 0 := by
  have h := congrArg (fun f => lin1 f j) (lgex Y m)
  beta_reduce at h
  rw [linear_coeff_subst_chain_rule (cc_e Y), linear_coeff_X_eq_ite] at h
  have h' : ∑ k, lin1 (e Y k) j * lin1 (l Y m) k = lin1 (e Y m) j := by
    simp only [linear_coeff_logarithm_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [h'] at h
  convert h
end Formalism.L2.FormalSeriesBounds.VP
