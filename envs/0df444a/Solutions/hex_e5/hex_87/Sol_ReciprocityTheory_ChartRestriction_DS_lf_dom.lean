-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lf_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:33:42.553171+00:00
-- url     : https://prove2.me/submissions/07eee39e-177d-432d-82bc-b4482adf5cde

import Definitions.hex_78.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents
import Definitions.hex_ab.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_WeylPos
import Definitions.hex_46.hex_66.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CarSumSqZeroOfAnti
import Definitions.hex_2a.hex_37.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockD
import Theorems.hex_b2.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_lf_rhoN_sub_nat
import Theorems.hex_7e.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_lf_rhoHol_eq
import Theorems.hex_52.hex_75.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kIrrHW_int
import Theorems.hex_e4.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_HW_rhoC_consec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hlam : StrictAnti lam) {M : Type*} [AddCommGroup M]
    [Module ℂ M] {F : Fin n → Fin n → Module.End ℂ M} (hF : Formalism.REAL.KRel ε F) {V : Submodule ℂ M}
    (hV : IsKIrrHW ε F (lowK ε lam) V) :
    ∀ a b, a < b → ε a = ε b →
      (lowK ε lam + (rhoHol ε - rhoN ε)) b ≤ (lowK ε lam + (rhoHol ε - rhoN ε)) a := by
  suffices H : ∀ d, ∀ a b : Fin n, b.val - a.val = d → a < b → ε a = ε b →
      (lowK ε lam + (rhoHol ε - rhoN ε)) b ≤ (lowK ε lam + (rhoHol ε - rhoN ε)) a by
    intro a b hab he
    exact H _ a b rfl hab he
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b hd hab he
    by_cases hmid : ∃ c, a < c ∧ c < b ∧ ε c = ε a
    · obtain ⟨c, hac, hcb, hce⟩ := hmid
      have hac' := Fin.lt_def.mp hac
      have hcb' := Fin.lt_def.mp hcb
      have h1 := ih (c.val - a.val) (by omega) a c rfl hac hce.symm
      have h2 := ih (b.val - c.val) (by omega) c b rfl hcb (hce.trans he)
      exact h2.trans h1
    · simp only [not_exists, not_and] at hmid
      have hC := HW.rhoC_consec ε hab he hmid
      obtain ⟨m, hm⟩ := HW.kIrrHW_int ε hF hV a b hab he
      obtain ⟨k, hk⟩ := lf_rhoN_sub_nat ε hab he
      have hH := lf_rhoHol_eq ε he
      have hl := hlam hab
      have hlk : lowK ε lam a - lowK ε lam b =
          lam a - lam b + (rhoN ε a - rhoN ε b) - (rhoC ε a - rhoC ε b) := by
        simp only [lowK, Pi.add_apply, Pi.sub_apply]
        ring
      have hkm : (k : ℝ) < m + 1 := by linarith
      have hkm' : k < m + 1 := by exact_mod_cast hkm
      have hkm'' : (k : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hkm'
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith
end ReciprocityTheory.ChartRestriction.DS
