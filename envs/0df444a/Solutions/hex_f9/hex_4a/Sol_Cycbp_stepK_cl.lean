-- Prove2me | solution 1 for Cycbp.stepK_cl
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:24:30.178529+00:00
-- url     : https://prove2.me/submissions/daf5c22f-886e-456e-a349-dc5bd73b900a

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_94.hex_19.Thm_Cycbp_Jg_sig_adj
import Theorems.hex_21.hex_9d.Thm_Cycbp_K3
import Theorems.hex_f6.hex_d2.Thm_Cycbp_K_arc

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

end Cycbp

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem proc_map (f : V ↪ W) (G : SimpleGraph V) (k i : ℕ) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [proc_succ, proc_succ, ih, step_map]

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Coord

variable {k : ℕ}

theorem cv_eq_iff (hk : 0 < k) {x y : ℤ} : cv hk x = cv hk y ↔ x % k = y % k := by
  rw [Fin.ext_iff, ← cv_val hk x, ← cv_val hk y]
  omega

end Coord

namespace Blk

end Blk

section J

variable {k : ℕ}

theorem sigF_cv (hk : 0 < k) (j : ℕ) (x : ℤ) : sigF hk j (cv hk x) = cv hk ((j : ℤ) - x) := by
  unfold sigF
  rw [cv_eq_iff, Int.sub_emod, cv_val, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod]

theorem Jg_map_sig (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) :
    (Jg k j).map (sig (by omega) j) = Jg k j := by
  have hk : 0 < k := by omega
  ext u v
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, h, rfl, rfl⟩
    exact (Jg_sig_adj hk2 hjk a b).mpr h
  · intro h
    refine ⟨sigF hk j u, sigF hk j v, ?_, sigF_sigF hk j u, sigF_sigF hk j v⟩
    rw [← Jg_sig_adj hk2 hjk, sigF_sigF, sigF_sigF]
    exact h

/-- **By σ.** The image under `σ : c_x ↦ c_{j-x}` of an edge of `J_i` is an edge of `J_i`. -/
theorem JJ_sig (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) (i : ℕ) {x y : ℤ}
    (h : (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y)) :
    (JJ k j i).Adj (cv (by omega) ((j : ℤ) - x)) (cv (by omega) ((j : ℤ) - y)) := by
  have hk : 0 < k := by omega
  have e := proc_map (sig hk j) (Jg k j) k i
  rw [Jg_map_sig hk2 hjk] at e
  rw [← sigF_cv hk j x, ← sigF_cv hk j y]
  change (proc k (Jg k j) i).Adj _ _
  rw [e, SimpleGraph.map_adj]
  exact ⟨_, _, h, rfl, rfl⟩

end J

section Use

variable {k : ℕ}

/-- `JJ_sig` with the images named. -/
theorem JJ_sig' (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) (i : ℕ) {x y x' y' : ℤ}
    (h : (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y)) (ex : x' = j - x) (ey : y' = j - y) :
    (JJ k j i).Adj (cv (by omega) x') (cv (by omega) y') := by
  rw [ex, ey]; exact JJ_sig hk2 hjk i h

end Use

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
variable {k : ℕ}
variable (hk5 : 5 ≤ k) {j g : ℕ} (hg2 : 2 ≤ g) (hj : j = 2 * g) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsHub k j g (by omega))
include hk5 hg2 hj hjh H

/-- **Step K, `|Y_g| ≥ 2`:** `Cl(g+1)`. -/
theorem solution (hY : 2 * j + 3 ≤ k) : HoldsCl k j (g + 1) (by omega) := by
  have hk2 : 2 ≤ k := by omega
  have hjk : j < k := by omega
  -- γ' v by σ
  have hγ : ∀ v : ℤ, 1 - (g : ℤ) ≤ v → v ≤ (j : ℤ) + g →
      (JJ k j (g + 1)).Adj (cv (by omega) ((j : ℤ) + g + 1)) (cv (by omega) v) := fun v h0 h1 =>
    JJ_sig' (by omega) hjk (g + 1) (K3 hk5 hg2 hj hjh H hY (v := (j : ℤ) - v) (by omega) (by omega))
      (by ring) (by ring)
  intro x y hC
  unfold Cl at hC
  push_cast at hC
  rcases (by omega : x = -(g : ℤ) - 1 ∨ x = (j : ℤ) + g + 1 ∨ (-(g : ℤ) ≤ x ∧ x ≤ (j : ℤ) + g)) with
    hx | hx | hx <;>
  rcases (by omega : y = -(g : ℤ) - 1 ∨ y = (j : ℤ) + g + 1 ∨ (-(g : ℤ) ≤ y ∧ y ≤ (j : ℤ) + g)) with
    hy | hy | hy
  · omega
  · omega
  · rw [hx]; exact K3 hk5 hg2 hj hjh H hY hy.1 (by omega)
  · omega
  · omega
  · rw [hx]; exact hγ y (by omega) hy.2
  · rw [hy]; exact (K3 hk5 hg2 hj hjh H hY hx.1 (by omega)).symm
  · rw [hy]; exact (hγ x (by omega) hx.2).symm
  · exact K_arc hk5 hg2 hj hjh H hx.1 hx.2 hy.1 hy.2 (by omega) (by omega) (by omega)
