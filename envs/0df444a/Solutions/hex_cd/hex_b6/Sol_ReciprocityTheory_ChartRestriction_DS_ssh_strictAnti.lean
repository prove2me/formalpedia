-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ssh_strictAnti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:54:15.994038+00:00
-- url     : https://prove2.me/submissions/3484670e-78a3-4436-beaa-d5bc8899823d

import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Theorems.hex_5d.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_ssh_root_le
import Theorems.hex_ca.hex_ac.Thm_ReciprocityTheory_ChartRestriction_DS_ssh_root_ge
import Theorems.hex_79.hex_f2.Thm_ReciprocityTheory_ChartRestriction_DS_ssh_rhoN_consec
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
variable {n : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hmono : StrictAnti lam) {h : ℝ}
    (hh : GapAtLeast ε lam h) (h2 : 2 < h) {N : Type*} [AddCommGroup N] [Module ℂ N]
    {E : Fin n → Fin n → Module.End ℂ N} (hE : IsGlRep E) (a b : Fin n) {W : Submodule ℂ N}
    (hW : IsKIrrHW ε E (lowK ε (lam - root a b)) W) : StrictAnti (lam - root a b) := by
  have hF : Formalism.REAL.KRel ε E := fun a b c d _ _ => hE a b c d
  cases n with
  | zero => exact fun x => x.elim0
  | succ m =>
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    have hxy : i.castSucc < i.succ := Fin.castSucc_lt_succ
    have hl := hmono hxy
    simp only [Pi.sub_apply]
    by_cases he : ε i.castSucc = ε i.succ
    · obtain ⟨N, hN⟩ := HW.kIrrHW_int ε hF hW _ _ hxy he
      have hbet : ∀ c, i.castSucc < c → c < i.succ → False := by
        intro c h1 h2
        rw [Fin.lt_def] at h1 h2
        simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
        omega
      have hC := HW.rhoC_consec ε hxy he (fun c h1 h2 => (hbet c h1 h2).elim)
      have hN' := ssh_rhoN_consec ε hxy he hbet
      simp only [lowK, Pi.add_apply, Pi.sub_apply] at hN
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      linarith
    · have hg := hh _ _ he
      rw [abs_of_pos (sub_pos.mpr hl)] at hg
      have := ssh_root_le a b i.castSucc
      have := ssh_root_ge a b i.succ
      linarith
end ReciprocityTheory.ChartRestriction.DS
