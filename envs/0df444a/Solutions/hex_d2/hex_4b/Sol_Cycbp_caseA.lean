-- Prove2me | solution 1 for Cycbp.caseA
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:30:39.278336+00:00
-- url     : https://prove2.me/submissions/dc7915f9-e26a-418b-8f27-27490e24e449

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Theorems.hex_31.hex_6b.Thm_Cycbp_mv_chord_up_prime
import Theorems.hex_95.hex_ed.Thm_Cycbp_mv_chord_down_prime
import Theorems.hex_e5.hex_f6.Thm_Cycbp_half
import Theorems.hex_d1.hex_a8.Thm_Cycbp_walk

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

@[simp] theorem proc_zero (k : ℕ) (G : SimpleGraph V) : proc k G 0 = G := rfl

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

section Coord

variable {k : ℕ}

theorem cv_eq_iff (hk : 0 < k) {x y : ℤ} : cv hk x = cv hk y ↔ x % k = y % k := by
  rw [Fin.ext_iff, ← cv_val hk x, ← cv_val hk y]
  omega

/-- Every vertex has a representative in every window. -/
theorem exists_cv (hk : 0 < k) (u : Fin k) (lo : ℤ) : ∃ x, lo ≤ x ∧ x < lo + k ∧ cv hk x = u := by
  have h1 := Int.emod_nonneg ((u.val : ℤ) - lo) (show (k : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos ((u.val : ℤ) - lo) (show (0 : ℤ) < k by omega)
  refine ⟨lo + ((u.val : ℤ) - lo) % k, by omega, by omega, ?_⟩
  apply Fin.ext
  have : ((cv hk (lo + ((u.val : ℤ) - lo) % k)).val : ℤ) = u.val := by
    rw [cv_val, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod,
      show lo + ((u.val : ℤ) - lo) = u.val by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  exact_mod_cast this

end Coord

namespace Blk

end Blk

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem cv_eq_of_dvd (hk : 0 < k) {a b : ℤ} (h : (k : ℤ) ∣ a - b) : cv hk a = cv hk b :=
  (cv_eq_iff hk).mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h))

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

section Cyc

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c)

/-- Representatives that differ by a small multiple of `k` name the same cycle vertex. -/
theorem cyc_shift {x y : ℤ} (h : x = y ∨ x = y + k ∨ x = y - k ∨ x = y + 2 * k ∨ x = y - 2 * k) :
    cyc hk c x = cyc hk c y := by
  unfold cyc
  congr 1
  apply cv_eq_of_dvd hk
  rcases h with h | h | h | h | h
  · exact ⟨0, by rw [h]; ring⟩
  · exact ⟨1, by rw [h]; ring⟩
  · exact ⟨-1, by rw [h]; ring⟩
  · exact ⟨2, by rw [h]; ring⟩
  · exact ⟨-2, by rw [h]; ring⟩

theorem CycOf.mono {G G' : SimpleGraph V} (h : CycOf hk c G) (hle : G ≤ G') : CycOf hk c G' :=
  fun x => hle (h x)

theorem CycOf.proc {G : SimpleGraph V} (h : CycOf hk c G) (i : ℕ) : CycOf hk c (proc k G i) :=
  h.mono hk (le_proc k G i)

variable {G : SimpleGraph V} (hcyc : CycOf hk c G)
include hc hcyc

end Cyc

section Walk

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c) {H : SimpleGraph V}
  (hcyc : CycOf hk c H)
include hc hcyc

/-- **Lemma "two-step walk".** From `u c_j ∈ H_r`, `u c_{j+β} ∈ H_{r+h-1}` for every `β ≢ ±1`. -/
theorem twostep (hk5 : 5 ≤ k) (hko : k % 2 = 1) {u : V} (hu : Off c u) {r : ℕ} {j : ℤ}
    (h : (proc k H r).Adj u (cyc hk c j)) {β : ℤ} (h0 : -2 * (k : ℤ) ≤ β) (h1 : β < 2 * k)
    (hn : NotPM1 k β) : (proc k H (r + (k - 3) / 2)).Adj u (cyc hk c (j + β)) := by
  obtain ⟨m, hm0, hm1, hβ⟩ := half hk5 hko h0 h1 hn
  have := walk hk hc hcyc (by omega) hu h ((k - 3) / 2) m (by omega) (by omega)
  rwa [cyc_shift hk (x := j + β) (y := j + 2 * m) (by omega)]

omit hc hcyc in
/-- Every cycle index has a representative in every window. -/
theorem cyc_rep (y lo : ℤ) : ∃ z, lo ≤ z ∧ z < lo + k ∧ cyc hk c y = cyc hk c z := by
  obtain ⟨z, h0, h1, hz⟩ := exists_cv hk (cv hk y) lo
  exact ⟨z, h0, h1, by unfold cyc; rw [hz]⟩

omit hcyc in
/-- Move (iv), first form, by representatives: `w c_p`, `w c_q ∈ G`, `q - p ≢ 0, -1` give
`c_{p+1} c_{q+2}` one round later. -/
theorem mv_chord_up {G : SimpleGraph V} (hG : CycOf hk c G) (hk3 : 3 ≤ k) {w : V} (hw : Off c w)
    {p q : ℤ} (h1 : G.Adj w (cyc hk c p)) (h2 : G.Adj w (cyc hk c q)) (r0 : -(k : ℤ) < q - p)
    (r1 : q - p < k) (n0 : q - p ≠ 0) (n1 : q - p ≠ -1) (n2 : q - p ≠ k - 1) :
    (step k G).Adj (cyc hk c (p + 1)) (cyc hk c (q + 2)) := by
  rcases (by omega : 1 ≤ q - p ∨ q - p ≤ -2) with h | h
  · have := mv_chord_up_prime hk hc hG hk3 hw (g := (q - p).toNat) (by omega) (by omega) h1
      (by rwa [show p + ((q - p).toNat : ℤ) = q by omega])
    rwa [show p + ((q - p).toNat : ℤ) + 2 = q + 2 by omega] at this
  · have := mv_chord_up_prime hk hc hG hk3 hw (g := (q - p + k).toNat) (by omega) (by omega) h1
      (by rwa [cyc_shift hk (x := p + ((q - p + k).toNat : ℤ)) (y := q) (by omega)])
    rwa [cyc_shift hk (x := p + ((q - p + k).toNat : ℤ) + 2) (y := q + 2) (by omega)] at this

omit hcyc in
/-- Move (iv), second form, by representatives: gives `c_{p-1} c_{q-2}`. -/
theorem mv_chord_down {G : SimpleGraph V} (hG : CycOf hk c G) (hk3 : 3 ≤ k) {w : V} (hw : Off c w)
    {p q : ℤ} (h1 : G.Adj w (cyc hk c p)) (h2 : G.Adj w (cyc hk c q)) (r0 : -(k : ℤ) < q - p)
    (r1 : q - p < k) (n0 : q - p ≠ 0) (n1 : q - p ≠ 1) (n2 : q - p ≠ 1 - k) :
    (step k G).Adj (cyc hk c (p - 1)) (cyc hk c (q - 2)) := by
  rcases (by omega : 1 ≤ p - q ∨ p - q ≤ -2) with h | h
  · have := mv_chord_down_prime hk hc hG hk3 hw (g := (p - q).toNat) (by omega) (by omega) h1
      (by rwa [show p - ((p - q).toNat : ℤ) = q by omega])
    rwa [show p - ((p - q).toNat : ℤ) - 2 = q - 2 by omega] at this
  · have := mv_chord_down_prime hk hc hG hk3 hw (g := (p - q + k).toNat) (by omega) (by omega) h1
      (by rwa [cyc_shift hk (x := p - ((p - q + k).toNat : ℤ)) (y := q) (by omega)])
    rwa [cyc_shift hk (x := p - ((p - q + k).toNat : ℤ) - 2) (y := q - 2) (by omega)] at this

end Walk

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
universe u
variable {V : Type u} {k : ℕ}
variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c) {H : SimpleGraph V}
  (hcyc : CycOf hk c H)
include hc hcyc

/-- **Case (A).** If some vertex `w` off `C` is adjacent to `c_{s₀}`, any two vertices of `C` are
adjacent in `H_h`. -/
theorem solution (hk5 : 5 ≤ k) (hko : k % 2 = 1) {w : V} (hw : Off c w) {s0 : ℤ}
    (hws : H.Adj w (cyc hk c s0)) {a a' : ℤ} (hne : cyc hk c a ≠ cyc hk c a') :
    (proc k H ((k - 1) / 2)).Adj (cyc hk c a) (cyc hk c a') := by
  obtain ⟨z, hz0, hz1, ez⟩ := cyc_rep hk (c := c) a s0
  obtain ⟨z', hz0', hz1', ez'⟩ := cyc_rep hk (c := c) a' s0
  rw [ez, ez'] at hne ⊢
  have hzz : z ≠ z' := fun e => hne (by rw [e])
  have hT : (k - 1) / 2 = (k - 3) / 2 + 1 := by omega
  -- cycle edges
  by_cases hc1 : z' = z + 1 ∨ z' = z + 1 - k
  · have := (hcyc.proc hk ((k - 1) / 2)) z
    rwa [cyc_shift hk (x := z + 1) (y := z') (by omega)] at this
  by_cases hc2 : z = z' + 1 ∨ z = z' + 1 - k
  · have := (hcyc.proc hk ((k - 1) / 2)) z'
    rw [cyc_shift hk (x := z' + 1) (y := z) (by omega)] at this
    exact this.symm
  -- w is adjacent to c_{s0+β}, β ≢ ±1, in H_{h-1}
  have tw : ∀ β : ℤ, -2 * (k : ℤ) ≤ β → β < 2 * k → NotPM1 k β →
      (proc k H ((k - 3) / 2)).Adj w (cyc hk c (s0 + β)) := fun β h0 h1 hn => by
    have := twostep hk hc hcyc hk5 hko hw (r := 0) (by rw [proc_zero]; exact hws) h0 h1 hn
    rwa [Nat.zero_add] at this
  have hG := hcyc.proc hk ((k - 3) / 2)
  rw [hT, proc_succ]
  by_cases c1 : z - s0 ≠ 0 ∧ z - s0 ≠ 2 ∧ z' - s0 ≠ 1 ∧ z' - s0 ≠ 3
  · have := mv_chord_up hk hc hG (by omega) hw (p := z - 1) (q := z' - 2)
      (by have := tw (z - 1 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z - 1 - s0) = z - 1 by ring] at this)
      (by have := tw (z' - 2 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z' - 2 - s0) = z' - 2 by ring] at this)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [show z - 1 + 1 = z by ring, show z' - 2 + 2 = z' by ring] at this
  by_cases c2 : z' - s0 ≠ 0 ∧ z' - s0 ≠ 2 ∧ z - s0 ≠ 1 ∧ z - s0 ≠ 3
  · have := mv_chord_up hk hc hG (by omega) hw (p := z' - 1) (q := z - 2)
      (by have := tw (z' - 1 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z' - 1 - s0) = z' - 1 by ring] at this)
      (by have := tw (z - 2 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z - 2 - s0) = z - 2 by ring] at this)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show z' - 1 + 1 = z' by ring, show z - 2 + 2 = z by ring] at this
    exact this.symm
  by_cases c3 : z - s0 ≠ 0 ∧ z - s0 ≠ k - 2 ∧ z' - s0 ≠ k - 3 ∧ z' - s0 ≠ k - 1
  · have := mv_chord_down hk hc hG (by omega) hw (p := z + 1) (q := z' + 2)
      (by have := tw (z + 1 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z + 1 - s0) = z + 1 by ring] at this)
      (by have := tw (z' + 2 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z' + 2 - s0) = z' + 2 by ring] at this)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [show z + 1 - 1 = z by ring, show z' + 2 - 2 = z' by ring] at this
  · have c4 : z' - s0 ≠ 0 ∧ z' - s0 ≠ k - 2 ∧ z - s0 ≠ k - 3 ∧ z - s0 ≠ k - 1 := by omega
    have := mv_chord_down hk hc hG (by omega) hw (p := z' + 1) (q := z + 2)
      (by have := tw (z' + 1 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z' + 1 - s0) = z' + 1 by ring] at this)
      (by have := tw (z + 2 - s0) (by omega) (by omega) (by unfold NotPM1; omega)
          rwa [show s0 + (z + 2 - s0) = z + 2 by ring] at this)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show z' + 1 - 1 = z' by ring, show z + 2 - 2 = z by ring] at this
    exact this.symm
