-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.ge_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:20:45.591821+00:00
-- url     : https://prove2.me/submissions/26788e9c-7d8f-4191-b14a-8e5afbe1ee24

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
theorem _root_.solution {x : C} (h : V.Ge 0 (x ^ V.l)) : V.Ge 0 x := by
  unfold VF.Ge at h ⊢
  by_contra hc
  have hc' : V.v x < 0 := not_le.1 hc
  have hl : V.l = (V.l - 1) + 1 := (Nat.sub_add_cancel V.l_prime.one_le).symm
  rw [AddValuation.map_pow, hl, succ_nsmul] at h
  have h1 : (V.l - 1) • V.v x ≤ 0 := nsmul_nonpos hc'.le (V.l - 1)
  have h2 : (V.l - 1) • V.v x + V.v x ≤ V.v x := by
    calc (V.l - 1) • V.v x + V.v x ≤ 0 + V.v x := add_le_add h1 le_rfl
      _ = V.v x := zero_add _
  exact absurd (le_trans h h2) (not_le.2 hc')
end Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
