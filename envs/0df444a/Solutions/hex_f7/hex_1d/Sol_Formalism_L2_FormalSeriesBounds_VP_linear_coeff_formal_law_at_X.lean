-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.linear_coeff_formal_law_at_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:59:38.886871+00:00
-- url     : https://prove2.me/submissions/fc63e560-965c-4ded-a30f-3a2741a23e3b

import Definitions.hex_18.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffSubstChainRule
import Definitions.hex_a2.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
import Theorems.hex_2d.hex_f8.Thm_Formalism_L2_FormalSeriesBounds_VP_linear_coeff_logarithm_eq_ite
import Theorems.hex_ed.hex_a2.Thm_Formalism_L2_FormalSeriesBounds_VP_linear_coeff_exponential_eq_ite
import Theorems.hex_e5.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_VP_exAt_X
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2f.hex_8a.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_X
import Theorems.hex_b9.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_e
import Theorems.hex_cc.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_exAt
import Theorems.hex_a0.hex_e9.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_mapAt
import Theorems.hex_25.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_VP_linear_coeff_eq_coeff_single
import Theorems.hex_d9.hex_74.Thm_Formalism_L2_FormalSeriesBounds_VP_linear_coeff_subst_chain_rule
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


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
include hε
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (m j : Fin dd) :
    lin1 (PhiAt Y ε (MvPowerSeries.X : Fin dd → MvPowerSeries (Fin dd) C) m) j =
      MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), j) 1) (ε m) := by
  unfold PhiAt
  rw [linear_coeff_subst_chain_rule (cc_mapAt hε (cc_exAt Y fun _ => cc_X _))]
  simp only [linear_coeff_logarithm_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [exAt_X]
  unfold mapAt
  rw [linear_coeff_subst_chain_rule (A := fun q : Fin 1 × Fin dd => e Y q.2) (fun q => cc_e Y q.2), Finset.sum_eq_single ((0 : Fin 1), j)]
  · rw [linear_coeff_exponential_eq_ite, if_pos rfl, one_mul, linear_coeff_eq_coeff_single]
  · intro q _ hq
    rw [linear_coeff_exponential_eq_ite, if_neg, zero_mul]
    intro h
    apply hq
    obtain ⟨q1, q2⟩ := q
    have : q1 = 0 := Subsingleton.elim _ _
    subst this
    exact Prod.ext rfl h
  · intro h; exact absurd (Finset.mem_univ _) h
end Formalism.L2.FormalSeriesBounds.VP
