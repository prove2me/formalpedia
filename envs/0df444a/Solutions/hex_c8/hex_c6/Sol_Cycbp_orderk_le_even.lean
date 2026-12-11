-- Prove2me | solution 1 for Cycbp.orderk_le_even
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:14:29.113247+00:00
-- url     : https://prove2.me/submissions/52928bbf-df2a-4b84-9bb7-33782a0a81c9

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_f2.hex_a0.Thm_Cycbp_emod_inj
import Theorems.hex_cf.hex_a1.Thm_Cycbp_cycle_path_ends
import Theorems.hex_b2.hex_8e.Thm_Cycbp_proc_coloring
import Theorems.hex_f5.hex_c7.Thm_Cycbp_proc_le_proc
import Theorems.hex_30.hex_ce.Thm_Cycbp_chord_theorem_even
import Theorems.hex_2d.hex_d1.Thm_Cycbp_chord_bip
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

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

/-- τ_k(G) ≤ t as soon as `G_t = G_{t+1}`. -/
theorem runTime_le {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = proc k G (t + 1)) : runTime k G ≤ t :=
  Nat.sInf_le h

/-- τ_k(G) ≤ t as soon as `G_t` is complete. -/
theorem runTime_le_of_top {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = ⊤) : runTime k G ≤ t :=
  runTime_le <| le_antisymm (proc_mono k G (Nat.le_succ t)) (h ▸ le_top)

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem HasKPath.exists_isPathFn {k : ℕ} {x y : V} (h : HasKPath G k x y) :
    ∃ f : ℕ → V, IsPathFn G k f x y := by
  obtain ⟨p, hp, hl⟩ := h
  refine ⟨fun i => p.getVert i, ⟨by omega, p.getVert_zero, ?_, ?_, ?_⟩⟩
  · rw [show k - 1 = p.length by omega]
    exact p.getVert_length
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i j hi hj e
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e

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

theorem cv_of_lt (hk : 0 < k) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < k) : ((cv hk x).val : ℤ) = x := by
  rw [cv_val, Int.emod_eq_of_lt h0 h1]

theorem cv_inj (hk : 0 < k) {lo x y : ℤ} (hx0 : lo ≤ x) (hx1 : x < lo + k) (hy0 : lo ≤ y)
    (hy1 : y < lo + k) (h : cv hk x = cv hk y) : x = y :=
  emod_inj hk hx0 hx1 hy0 hy1 ((cv_eq_iff hk).mp h)

end Coord

namespace Blk

end Blk

section J

variable {k : ℕ}

theorem cv_ne_succ (hk2 : 2 ≤ k) (x : ℤ) : cv (k := k) (by omega) x ≠ cv (k := k) (by omega) (x + 1) := by
  intro h
  have h' := (cv_eq_iff (by omega)).mp h
  have := Int.emod_emod_of_dvd x (dvd_refl (k : ℤ))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show x - (x + 1) = -1 by ring] at h'
  have h2 : (-1 : ℤ) % k = k - 1 := by
    rw [show (-1 : ℤ) = (k - 1) + k * (-1) by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [h2] at h'
  omega

theorem Jg_cyc (hk2 : 2 ≤ k) (j : ℕ) (x : ℤ) :
    (Jg k j).Adj (cv (by omega) x) (cv (by omega) (x + 1)) := by
  refine ⟨cv_ne_succ hk2 x, Or.inl ?_⟩
  rw [cv_val, cv_val, ← Int.sub_emod, show x + 1 - x = 1 by ring]
  exact Int.emod_eq_of_lt (by omega) (by omega)

end J

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem cv_self (hk : 0 < k) (u : Fin k) : cv hk (u.val : ℤ) = u := by
  apply Fin.ext
  have := cv_of_lt hk (x := (u.val : ℤ)) (by omega) (by omega)
  exact_mod_cast this

theorem cv_eq_of_dvd (hk : 0 < k) {a b : ℤ} (h : (k : ℤ) ∣ a - b) : cv hk a = cv hk b :=
  (cv_eq_iff hk).mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h))

theorem dvd_of_emod_one (hk2 : 2 ≤ k) {a : ℤ} (h : a % k = 1) : (k : ℤ) ∣ a - 1 := by
  apply Int.dvd_of_emod_eq_zero
  rw [Int.sub_emod, h, show (1 : ℤ) % k = 1 from Int.emod_eq_of_lt (by omega) (by omega), sub_self,
    Int.zero_emod]

/-- Adjacency in `J(k,j)` by representatives. -/
theorem Jg_adj_cv (hk2 : 2 ≤ k) {j : ℕ} {x y : ℤ}
    (h : (Jg k j).Adj (cv (by omega) x) (cv (by omega) y)) :
    (y - x) % k = 1 ∨ (x - y) % k = 1 ∨ (x % k = 0 ∧ y % k = j) ∨ (x % k = j ∧ y % k = 0) := by
  have hk : 0 < k := by omega
  obtain ⟨-, h⟩ := h
  have ex := cv_val hk x
  have ey := cv_val hk y
  rw [ex, ey, ← Int.sub_emod, ← Int.sub_emod] at h
  rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)) <;> omega
  · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)) <;> omega

theorem proc_proc {V : Type u} (k : ℕ) (G : SimpleGraph V) (a b : ℕ) :
    proc k (proc k G a) b = proc k G (b + a) := by
  unfold proc; rw [Function.iterate_add_apply]

theorem map_top_of_surj {V : Type u} {W : Type*} (φ : V ↪ W) (hφ : Function.Surjective φ) :
    (⊤ : SimpleGraph V).map φ = ⊤ := by
  ext a b
  rw [SimpleGraph.map_adj]
  simp only [top_adj]
  constructor
  · rintro ⟨a', b', h, rfl, rfl⟩; exact φ.injective.ne h
  · intro hab
    obtain ⟨a', rfl⟩ := hφ a
    obtain ⟨b', rfl⟩ := hφ b
    exact ⟨a', b', fun e => hab (by rw [e]), rfl, rfl⟩

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k : ℕ}

/-- In particular `J(k,j)` with `j` even is complete after `k/2` rounds. -/
theorem chord_le_half (hk6 : 6 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0)
    (hjh : 2 * j ≤ k) : JJ k j (k / 2) = ⊤ := by
  have h := proc_mono k (Jg k j) (show (k - j) / 2 + 1 ≤ k / 2 by omega)
  have e := chord_theorem_even hk6 hke hj2 hje hjh
  unfold JJ at e ⊢
  rw [e] at h
  exact top_le_iff.mp h

/-- For odd `j`, every pair with odd index sum is an edge after `k/2 - 1` rounds. -/
theorem chord_bip_le (hk6 : 6 ≤ k) (hke : k % 2 = 0) {j : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1)
    (hjh : 2 * j ≤ k) (u v : Fin k) (huv : (u.val + v.val) % 2 = 1) :
    (JJ k j (k / 2 - 1)).Adj u v :=
  proc_mono k (Jg k j) (show (k - j) / 2 + 1 ≤ k / 2 - 1 by omega) (chord_bip hk6 hke hj3 hjo hjh u v huv)

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

/-- A chord of a Hamiltonian cycle `E 0, …, E (k-1)` of `G1` gives a rotated copy of `J(k,j)` in
`G1`, `2 ≤ j ≤ k/2`, where `j` has the parity of the sum of the two positions (`k` even). -/
theorem exists_rot {V : Type u} [Fintype V] (hk2 : 2 ≤ k) (hke : k % 2 = 0)
    (hV : Fintype.card V = k) {G1 : SimpleGraph V} {E : Fin k → V} (hEi : Function.Injective E)
    (hcyc : ∀ p q : Fin k, (Jg k 1).Adj p q → G1.Adj (E p) (E q))
    {p q : Fin k} (hpq : G1.Adj (E p) (E q)) (hnc : ¬ (Jg k 1).Adj p q) :
    ∃ (s : Fin k) (j : ℕ) (φ : Fin k ↪ V), 2 ≤ j ∧ 2 * j ≤ k ∧ j % 2 = (p.val + q.val) % 2 ∧
      Function.Surjective φ ∧ (Jg k j).map φ ≤ G1 ∧
      ∀ z : Fin k, φ z = E (cv (by omega) ((s.val : ℤ) + z.val)) := by
  have hk : 0 < k := by omega
  have hp := p.isLt
  have hq := q.isLt
  have hne' : p ≠ q := fun e => G1.ne_of_adj hpq (by rw [e])
  have hpv : p.val ≠ q.val := fun e => hne' (Fin.ext e)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = (q.val + k - p.val) % k := ⟨_, rfl⟩
  have hdk : d < k := hd ▸ Nat.mod_lt _ hk
  have hdq : (k : ℤ) ∣ (q.val : ℤ) - (p.val + d) := by
    obtain ⟨m, hm⟩ : ∃ m, m = (q.val + k - p.val) / k := ⟨_, rfl⟩
    have h1 := Nat.mod_add_div (q.val + k - p.val) k
    rw [← hd, ← hm] at h1
    have h2 : ((d + k * m : ℕ) : ℤ) = ((q.val + k - p.val : ℕ) : ℤ) := by rw [h1]
    push_cast [show p.val ≤ q.val + k by omega] at h2
    exact ⟨(m : ℤ) - 1, by linarith⟩
  -- the cyclic distance d is not 0, 1, k-1
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0] at hdq
    apply hpv
    have := cv_eq_of_dvd hk hdq
    rw [Nat.cast_zero, add_zero, cv_self, cv_self] at this
    exact congrArg Fin.val this.symm
  have hd1 : d ≠ 1 ∧ d ≠ k - 1 := by
    constructor
    · intro h1; apply hnc
      have e : cv hk (q.val : ℤ) = cv hk ((p.val : ℤ) + 1) := by
        rw [h1] at hdq; exact cv_eq_of_dvd hk (by push_cast at hdq; exact hdq)
      rw [cv_self] at e
      rw [e]
      have := Jg_cyc hk2 1 (p.val : ℤ)
      rwa [cv_self] at this
    · intro h1; apply hnc
      have e : cv hk (p.val : ℤ) = cv hk ((q.val : ℤ) + 1) := by
        rw [h1] at hdq
        apply cv_eq_of_dvd hk
        obtain ⟨m, hm⟩ := hdq
        exact ⟨-m - 1, by push_cast [show 1 ≤ k by omega] at hm ⊢; linarith⟩
      rw [cv_self] at e
      rw [e]
      have := (Jg_cyc hk2 1 (q.val : ℤ)).symm
      rwa [cv_self] at this
  have hpar : d % 2 = (p.val + q.val) % 2 := by
    have d2 : (2 : ℤ) ∣ (k : ℤ) := Int.dvd_of_emod_eq_zero (by omega)
    have := Int.emod_eq_zero_of_dvd (dvd_trans d2 hdq)
    omega
  obtain ⟨s, t, j, hj2, hjh, hjp, hst, hadj⟩ : ∃ s t : Fin k, ∃ j : ℕ, 2 ≤ j ∧ 2 * j ≤ k ∧
      j % 2 = (p.val + q.val) % 2 ∧ (k : ℤ) ∣ (t.val : ℤ) - (s.val + j) ∧ G1.Adj (E s) (E t) := by
    by_cases hdh : 2 * d ≤ k
    · exact ⟨p, q, d, by omega, hdh, hpar, hdq, hpq⟩
    · refine ⟨q, p, k - d, by omega, by omega, by omega, ?_, hpq.symm⟩
      obtain ⟨m, hm⟩ := hdq
      exact ⟨-m - 1, by push_cast [show d ≤ k by omega]; linarith⟩
  -- the rotation φ(c_x) = E(c_{s+x})
  let φf : Fin k → V := fun z => E (cv hk ((s.val : ℤ) + z.val))
  have hφi : Function.Injective φf := by
    intro z w e
    have e' := hEi e
    have := cv_inj hk (lo := (s.val : ℤ)) (by omega) (by omega) (by omega) (by omega) e'
    exact Fin.ext (by omega)
  let φ : Fin k ↪ V := ⟨φf, hφi⟩
  have hφs : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φf).mpr ⟨hφi, by simp [hV]⟩).2
  have hJ : (Jg k j).map φ ≤ G1 := by
    intro a b hab
    rw [SimpleGraph.map_adj] at hab
    obtain ⟨z, w, hzw, rfl, rfl⟩ := hab
    have hz := z.isLt
    have hw := w.isLt
    rw [← cv_self hk z, ← cv_self hk w] at hzw
    change G1.Adj (E (cv hk ((s.val : ℤ) + z.val))) (E (cv hk ((s.val : ℤ) + w.val)))
    rcases Jg_adj_cv hk2 hzw with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e : cv hk ((s.val : ℤ) + w.val) = cv hk ((s.val : ℤ) + z.val + 1) := by
        apply cv_eq_of_dvd hk
        have := dvd_of_emod_one hk2 h
        rwa [show (s.val : ℤ) + w.val - ((s.val : ℤ) + z.val + 1) = (w.val : ℤ) - z.val - 1 by ring]
      rw [e]; exact hcyc _ _ (Jg_cyc hk2 1 _)
    · have e : cv hk ((s.val : ℤ) + z.val) = cv hk ((s.val : ℤ) + w.val + 1) := by
        apply cv_eq_of_dvd hk
        have := dvd_of_emod_one hk2 h
        rwa [show (s.val : ℤ) + z.val - ((s.val : ℤ) + w.val + 1) = (z.val : ℤ) - w.val - 1 by ring]
      rw [e]; exact (hcyc _ _ (Jg_cyc hk2 1 _)).symm
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
      have ez : cv hk ((s.val : ℤ) + z.val) = s := by rw [h1, add_zero, cv_self]
      have ew : cv hk ((s.val : ℤ) + w.val) = t := by
        rw [h2, ← cv_self hk t]; exact (cv_eq_of_dvd hk hst).symm
      rw [ez, ew]; exact hadj
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
      have ez : cv hk ((s.val : ℤ) + w.val) = s := by rw [h2, add_zero, cv_self]
      have ew : cv hk ((s.val : ℤ) + z.val) = t := by
        rw [h1, ← cv_self hk t]; exact (cv_eq_of_dvd hk hst).symm
      rw [ez, ew]; exact hadj.symm
  exact ⟨s, j, φ, hj2, hjh, hjp, hφs, hJ, fun z => rfl⟩

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {k : ℕ}

/-- **Theorem E4 (order exactly `k`).** For even `k ≥ 6` and any graph `G` on exactly `k` vertices,
`τ_k(G) ≤ k/2 + 1`. -/
theorem solution {V : Type u} [Fintype V] (hk6 : 6 ≤ k) (hke : k % 2 = 0) (G : SimpleGraph V)
    (hV : Fintype.card V = k) : runTime k G ≤ k / 2 + 1 := by
  have hk : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  by_cases hst : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y
  · have hs : step k G = G := by
      ext x y
      constructor
      · rintro (h | ⟨hne, hp⟩)
        · exact h
        · exact hst x y hne hp
      · exact Or.inl
    have : runTime k G ≤ 0 := runTime_le (by rw [proc_succ, proc_zero, hs])
    omega
  push Not at hst
  obtain ⟨x, y, hne, hp, hnadj⟩ := hst
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  -- the Hamiltonian path as a bijection `E : Fin k → V`
  let E : Fin k → V := fun t => f t.val
  have hEi : Function.Injective E := fun s t e => Fin.ext (hf.inj _ _ s.2 t.2 e)
  have hEb : Function.Bijective E :=
    (Fintype.bijective_iff_injective_and_card E).mpr ⟨hEi, by simp [hV]⟩
  set G1 := proc k G 1 with hG1
  have hG1s : G1 = step k G := by rw [hG1, proc_succ, proc_zero]
  -- the Hamiltonian cycle E(0) E(1) ⋯ E(k-1) E(0) in G_1
  have hstep : ∀ p q : Fin k, ((q.val : ℤ) - p.val) % k = 1 → G1.Adj (E p) (E q) := by
    intro p q h
    have hpl := p.isLt
    have hql := q.isLt
    rw [hG1s]
    by_cases hpq : p.val < q.val
    · have e := emod_inj hk (lo := 0) (x := (q.val : ℤ) - p.val) (y := 1) (by omega) (by omega)
        (by omega) (by omega) (by rw [h, Int.emod_eq_of_lt (by omega) (by omega)])
      apply le_step
      have := hf.adj p.val (by omega)
      simp only [E]
      rwa [show q.val = p.val + 1 by omega]
    · have e := emod_inj hk (lo := -(k : ℤ) + 1) (x := (q.val : ℤ) - p.val) (y := 1 - k) (by omega)
        (by omega) (by omega) (by omega)
        (by rw [h, show (1 : ℤ) - k = 1 + k * (-1) by ring, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (by omega) (by omega)])
      have hp' : p.val = k - 1 := by omega
      have hq' : q.val = 0 := by omega
      simp only [E, hp', hq']
      rw [hf.start, hf.stop]
      exact Or.inr ⟨hne.symm, hp.symm⟩
  have hcyc : ∀ p q : Fin k, (Jg k 1).Adj p q → G1.Adj (E p) (E q) := by
    intro p q h
    rw [← cv_self hk p, ← cv_self hk q] at h
    rcases Jg_adj_cv hk2 h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hstep p q h
    · exact (hstep q p h).symm
    · apply hstep p q
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
      rw [show (q.val : ℤ) - p.val = 1 by push_cast at h2; omega]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · apply (hstep q p _).symm
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
      rw [show (p.val : ℤ) - q.val = 1 by push_cast at h1; omega]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  have d2 : (2 : ℤ) ∣ (k : ℤ) := Int.dvd_of_emod_eq_zero (by omega)
  by_cases hev : ∃ p q : Fin k, G1.Adj (E p) (E q) ∧ (p.val + q.val) % 2 = 0
  · -- a chord with `j` even: complete after `k/2` more rounds
    obtain ⟨p, q, hpq, hpar⟩ := hev
    have hnc : ¬ (Jg k 1).Adj p q := by
      rintro ⟨-, h⟩
      have f1 := Int.emod_emod_of_dvd ((q.val : ℤ) - p.val) d2
      have f2 := Int.emod_emod_of_dvd ((p.val : ℤ) - q.val) d2
      omega
    obtain ⟨s, j, φ, hj2, hjh, hjp, hφs, hJ, -⟩ := exists_rot hk2 hke hV hEi hcyc hpq hnc
    have htop : proc k G (k / 2 + 1) = ⊤ := by
      apply top_le_iff.mp
      have h1 := proc_le_proc (k := k) hJ (k / 2)
      rw [proc_map, show proc k (Jg k j) (k / 2) = ⊤ from chord_le_half hk6 hke hj2 (by omega) hjh,
        map_top_of_surj φ hφs, hG1, proc_proc] at h1
      exact h1
    exact runTime_le_of_top htop
  push Not at hev
  -- `G_1` is bipartite with the classes of the cycle
  let Eq := Equiv.ofBijective E hEb
  let col : V → Bool := fun v => decide ((Eq.symm v).val % 2 = 1)
  have hc : ∀ a b : V, col a ≠ col b ↔ ((Eq.symm a).val + (Eq.symm b).val) % 2 = 1 := by
    intro a b
    rw [show col a = decide ((Eq.symm a).val % 2 = 1) from rfl,
      show col b = decide ((Eq.symm b).val % 2 = 1) from rfl, ne_eq, decide_eq_decide]
    omega
  have hcol : ∀ a b : V, G1.Adj a b → col a ≠ col b := by
    intro a b hab
    have := hev (Eq.symm a) (Eq.symm b) (by
      change G1.Adj (Eq (Eq.symm a)) (Eq (Eq.symm b))
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    exact (hc a b).mpr (by omega)
  let c : G1.Coloring Bool := Coloring.mk col (fun {a b} hab => hcol a b hab)
  have heven : Even k := Nat.even_iff.mpr hke
  by_cases hch : ∃ p q : Fin k, G1.Adj (E p) (E q) ∧ ¬ (Jg k 1).Adj p q
  · -- a chord with `j ≥ 3` odd: all pairs between the classes after `k/2 - 1` more rounds
    obtain ⟨p, q, hpq, hnc⟩ := hch
    obtain ⟨s, j, φ, hj2, hjh, hjp, hφs, hJ, hφ⟩ := exists_rot hk2 hke hV hEi hcyc hpq hnc
    have hpo : (p.val + q.val) % 2 ≠ 0 := hev p q hpq
    have hfull : ∀ a b : V, col a ≠ col b → (proc k G1 (k / 2 - 1)).Adj a b := by
      intro a b hab
      obtain ⟨u, rfl⟩ := hφs a
      obtain ⟨v, rfl⟩ := hφs b
      have h1 := proc_le_proc (k := k) hJ (k / 2 - 1)
      rw [proc_map] at h1
      apply h1
      rw [SimpleGraph.map_adj]
      refine ⟨u, v, chord_bip_le hk6 hke (by omega) (by omega) hjh u v ?_, rfl, rfl⟩
      have hab' := (hc _ _).mp hab
      have eu : Eq.symm (φ u) = cv hk ((s.val : ℤ) + u.val) := by
        rw [hφ u]; exact Equiv.ofBijective_symm_apply_apply E hEb _
      have ev : Eq.symm (φ v) = cv hk ((s.val : ℤ) + v.val) := by
        rw [hφ v]; exact Equiv.ofBijective_symm_apply_apply E hEb _
      rw [eu, ev] at hab'
      have e1 := cv_val hk ((s.val : ℤ) + u.val)
      have e2 := cv_val hk ((s.val : ℤ) + v.val)
      have f1 := Int.emod_emod_of_dvd ((s.val : ℤ) + u.val) d2
      have f2 := Int.emod_emod_of_dvd ((s.val : ℤ) + v.val) d2
      omega
    have hstab : proc k G1 (k / 2 - 1) = proc k G1 (k / 2 - 1 + 1) := by
      apply le_antisymm (proc_mono k G1 (Nat.le_succ _))
      intro a b hab
      exact hfull a b (proc_coloring heven c _ a b hab)
    rw [hG1, proc_proc, proc_proc] at hstab
    have := runTime_le hstab
    omega
  · -- G_1 is the cycle: stable
    push Not at hch
    have hs : step k G1 = G1 := by
      ext a b
      constructor
      · rintro (h | ⟨hab, hp⟩)
        · exact h
        obtain ⟨g, hg⟩ := hp.exists_isPathFn
        have hg' : IsPathFn (Jg k 1) k (fun t => Eq.symm (g t)) (Eq.symm a) (Eq.symm b) :=
          { pos := hg.pos
            start := by rw [hg.start]
            stop := by rw [hg.stop]
            adj := fun t ht => hch _ _ (by
              change G1.Adj (Eq (Eq.symm (g t))) (Eq (Eq.symm (g (t + 1))))
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hg.adj t ht)
            inj := fun t₁ t₂ h₁ h₂ e => hg.inj t₁ t₂ h₁ h₂ (Eq.symm.injective e) }
        have := hcyc _ _ (cycle_path_ends (by omega) hg')
        change G1.Adj (Eq (Eq.symm a)) (Eq (Eq.symm b)) at this
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      · exact Or.inl
    have : runTime k G ≤ 1 := runTime_le (by rw [proc_succ k G 1, ← hG1, hs])
    omega
