-- Prove2me | solution 1 for Cycbp.maxRunTime_ge_half
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:15:00.726644+00:00
-- url     : https://prove2.me/submissions/ccadeacc-e030-449d-bbcf-5d880ada6fce

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP
import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_d9.hex_7b.Thm_Cycbp_IsPathFn_interior
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_f2.hex_a0.Thm_Cycbp_emod_inj
import Theorems.hex_97.hex_af.Thm_Cycbp_C0a
import Theorems.hex_89.hex_38.Thm_Cycbp_C0b
import Theorems.hex_f5.hex_c7.Thm_Cycbp_proc_le_proc
import Theorems.hex_30.hex_ce.Thm_Cycbp_chord_theorem_even
import Theorems.hex_c8.hex_c6.Thm_Cycbp_orderk_le_even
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

/-- Once the process repeats a graph it is constant from then on. -/
theorem proc_eq_of_stable {k : ℕ} {G : SimpleGraph V} {i : ℕ}
    (h : proc k G i = proc k G (i + 1)) : ∀ j, i ≤ j → proc k G j = proc k G i := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [proc_succ, ih, ← proc_succ, ← h]

/-- On a finite vertex set the process stabilises. -/
theorem exists_proc_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    ∃ i, proc k G i = proc k G (i + 1) := by
  by_contra hne
  push Not at hne
  have hsm : StrictMono (proc k G) :=
    strictMono_nat_of_lt_succ fun i =>
      lt_of_le_of_ne (proc_mono k G (Nat.le_succ i)) (hne i)
  have : Finite (SimpleGraph V) := by
    classical
    have := Fintype.ofFinite V
    infer_instance
  exact not_injective_infinite_finite _ hsm.injective

theorem proc_runTime_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    proc k G (runTime k G) = proc k G (runTime k G + 1) :=
  Nat.sInf_mem (exists_proc_stable k G)

/-- If `G_t ≠ G_{t+1}` then τ_k(G) > t. -/
theorem lt_runTime [Finite V] {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t ≠ proc k G (t + 1)) : t < runTime k G := by
  by_contra hle
  push Not at hle
  exact h (by
    rw [proc_eq_of_stable (proc_runTime_stable k G) t hle,
      proc_eq_of_stable (proc_runTime_stable k G) (t + 1) (by omega)])

theorem runTime_le_maxRunTime (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    runTime k G ≤ maxRunTime k n :=
  Finset.le_sup (f := fun G : SimpleGraph (Fin n) => runTime k G) (Finset.mem_univ G)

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

/-- On exactly `k` vertices a `k`-vertex path visits every vertex. -/
theorem IsPathFn.surj [Fintype V] {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y)
    (hV : Fintype.card V = k) (v : V) : ∃ i, i < k ∧ f i = v := by
  let g : Fin k → V := fun i => f i
  have hg : Function.Injective g := fun i j e => Fin.ext (h.inj _ _ i.2 j.2 e)
  have hb : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp [hV]⟩
  obtain ⟨i, hi⟩ := hb.2 v
  exact ⟨i, i.2, hi⟩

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

theorem runTime_map (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) :
    runTime k (G.map f) = runTime k G := by
  unfold runTime
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, proc_map, (SimpleGraph.map_injective f).eq_iff]

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem proc_proc {V : Type u} (k : ℕ) (G : SimpleGraph V) (a b : ℕ) :
    proc k (proc k G a) b = proc k G (b + a) := by
  unfold proc; rw [Function.iterate_add_apply]

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- A pair absent at time `T` and present at time `t` forces `τ > T`. -/
theorem lt_runTime_of_adj {V : Type u} [Finite V] {k : ℕ} {G : SimpleGraph V} {a b : V} {T t : ℕ}
    (hT : ¬ (proc k G T).Adj a b) (ht : (proc k G t).Adj a b) : T < runTime k G := by
  apply lt_runTime
  intro hst
  rcases le_or_gt T t with h | h
  · exact hT (by rw [← proc_eq_of_stable hst t h]; exact ht)
  · exact hT (proc_mono k G h.le ht)

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

/-- A path on `k` vertices with an inner chord: the path `k-1, 0, 1, …, k-2` and the chord `0 2`. -/
def Bg (k : ℕ) : SimpleGraph (Fin k) where
  Adj x y := x.val ≠ y.val ∧
    ((x.val + 1 = y.val ∧ y.val + 1 < k) ∨ (y.val + 1 = x.val ∧ x.val + 1 < k) ∨
      (x.val + 1 = k ∧ y.val = 0) ∨ (y.val + 1 = k ∧ x.val = 0) ∨
      (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0))
  symm := ⟨fun x y h => by omega⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem Bg_adj {x y : Fin k} :
    (Bg k).Adj x y ↔ (x.val ≠ y.val ∧
      ((x.val + 1 = y.val ∧ y.val + 1 < k) ∨ (y.val + 1 = x.val ∧ x.val + 1 < k) ∨
        (x.val + 1 = k ∧ y.val = 0) ∨ (y.val + 1 = k ∧ x.val = 0) ∨
        (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0))) :=
  Iff.rfl

/-- On exactly `k ≥ 3` vertices, a vertex with a single neighbour is an end of every `k`-path. -/
theorem end_of_leaf {V : Type u} [Fintype V] {G : SimpleGraph V} (hk : 3 ≤ k)
    (hV : Fintype.card V = k) {f : ℕ → V} {x y v a : V} (hf : IsPathFn G k f x y)
    (hN : ∀ w, G.Adj v w → w = a) : v = x ∨ v = y := by
  obtain ⟨i, hi, rfl⟩ := hf.surj hV v
  by_contra hc
  push Not at hc
  have hi0 : i ≠ 0 := by rintro rfl; exact hc.1 hf.start
  have hik : i ≠ k - 1 := by rintro rfl; exact hc.2 hf.stop
  have hint := hf.interior (i := i) (by omega) (by omega) (a := a) (b := a)
    (fun w hw => Or.inl (hN w hw))
  have e : f (i - 1) = f (i + 1) := by
    rcases hint with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  have := hf.inj _ _ (by omega) (by omega) e
  omega

/-- The Hamiltonian path `k-1, 0, 1, …, k-2` of `Bg k`. -/
def BgPath (k : ℕ) (hk : 0 < k) (t : ℕ) : Fin k :=
  if t = 0 then ⟨k - 1, by omega⟩ else ⟨min (t - 1) (k - 1), by omega⟩

theorem BgPath_val (hk : 0 < k) (t : ℕ) :
    (BgPath k hk t).val = if t = 0 then k - 1 else min (t - 1) (k - 1) := by
  unfold BgPath
  split_ifs <;> rfl

/-- Round 1 closes the cycle. -/
theorem Bg_close (hk : 6 ≤ k) :
    (step k (Bg k)).Adj ⟨k - 1, by omega⟩ ⟨k - 2, by omega⟩ := by
  have hk0 : 0 < k := by omega
  refine Or.inr ⟨fun h => by have := congrArg Fin.val h; simp only at this; omega, ?_⟩
  refine IsPathFn.hasKPath (f := BgPath k hk0) ⟨hk0, ?_, ?_, ?_, ?_⟩
  · apply Fin.ext; rw [BgPath_val]; simp
  · apply Fin.ext; rw [BgPath_val]; simp only; split_ifs <;> omega
  · intro t ht
    rw [Bg_adj, BgPath_val, BgPath_val]
    split_ifs <;> first | omega | contradiction
  · intro i j hi hj h
    have := congrArg Fin.val h
    rw [BgPath_val, BgPath_val] at this
    split_ifs at this <;> omega

/-- **Round 1** adds exactly the edge between the two leaves. -/
theorem Bg_step (hk : 6 ≤ k) {x y : Fin k} :
    (step k (Bg k)).Adj x y ↔ ((Bg k).Adj x y ∨ (x.val = k - 1 ∧ y.val = k - 2) ∨
      (x.val = k - 2 ∧ y.val = k - 1)) := by
  have hV : Fintype.card (Fin k) = k := Fintype.card_fin k
  constructor
  · rintro (h | ⟨-, hp⟩)
    · exact Or.inl h
    obtain ⟨f, hf⟩ := hp.exists_isPathFn
    have h1 := end_of_leaf (by omega) hV hf (v := ⟨k - 1, by omega⟩) (a := ⟨0, by omega⟩)
      (fun w hw => by rw [Bg_adj] at hw; apply Fin.ext; simp only at hw ⊢; omega)
    have h2 := end_of_leaf (by omega) hV hf (v := ⟨k - 2, by omega⟩) (a := ⟨k - 3, by omega⟩)
      (fun w hw => by rw [Bg_adj] at hw; apply Fin.ext; simp only at hw ⊢; omega)
    have a1 : x.val = k - 1 ∨ y.val = k - 1 := by
      rcases h1 with h | h
      · exact Or.inl (congrArg Fin.val h).symm
      · exact Or.inr (congrArg Fin.val h).symm
    have a2 : x.val = k - 2 ∨ y.val = k - 2 := by
      rcases h2 with h | h
      · exact Or.inl (congrArg Fin.val h).symm
      · exact Or.inr (congrArg Fin.val h).symm
    right
    omega
  · rintro (h | h | h)
    · exact Or.inl h
    · have := Bg_close hk
      rwa [show (⟨k - 1, by omega⟩ : Fin k) = x from Fin.ext h.1.symm,
        show (⟨k - 2, by omega⟩ : Fin k) = y from Fin.ext h.2.symm] at this
    · have := (Bg_close hk).symm
      rwa [show (⟨k - 1, by omega⟩ : Fin k) = y from Fin.ext h.2.symm,
        show (⟨k - 2, by omega⟩ : Fin k) = x from Fin.ext h.1.symm] at this

theorem Bg_one_adj (hk : 6 ≤ k) {x y : Fin k} :
    (proc k (Bg k) 1).Adj x y ↔ ((Bg k).Adj x y ∨ (x.val = k - 1 ∧ y.val = k - 2) ∨
      (x.val = k - 2 ∧ y.val = k - 1)) := by
  rw [proc_succ, proc_zero]; exact Bg_step hk

/-- After round 1 the vertices `3, …, k-2` have exactly their two path-neighbours. -/
theorem Bg_mid_one (hk : 6 ≤ k) (v : Fin k) (h3 : 3 ≤ v.val) (h : v.val + 2 ≤ k) :
    Mid (proc k (Bg k) 1) v := by
  intro w
  have hw := w.isLt
  rw [Bg_one_adj hk, Bg_adj]
  omega

/-- One round of the degree-2 lemma in value coordinates. -/
theorem mid_step {G : SimpleGraph (Fin k)} (hk : 3 ≤ k) {v : Fin k} (hv2 : 2 ≤ v.val)
    (hv1 : v.val + 1 < k) (b' : Fin k) (hv : Mid G v) (ha : Mid G ⟨v.val - 1, by omega⟩)
    (hb : ∀ u, G.Adj ⟨v.val + 1, hv1⟩ u → u = v ∨ u = b') : Mid (step k G) v := by
  have hV : Fintype.card (Fin k) = k := Fintype.card_fin k
  let a : Fin k := ⟨v.val - 1, by omega⟩
  let b : Fin k := ⟨v.val + 1, hv1⟩
  have key := C0b (G := G) (k := k) hk hV (v := v) (a := a) (b := b)
    (a' := ⟨v.val - 2, by omega⟩) (b' := b')
    ((hv a).mpr (Or.inl (by simp only [a]; omega))) ((hv b).mpr (Or.inr rfl))
    (by intro e; have := congrArg Fin.val e; simp only [a, b] at this; omega)
    (fun w hw => by
      rw [hv w] at hw
      rcases hw with hw | hw
      · left; apply Fin.ext; simp only [a]; omega
      · right; apply Fin.ext; simp only [b]; omega)
    (fun u hu => by
      rw [ha u] at hu
      rcases hu with hu | hu
      · right; apply Fin.ext; simp only at hu ⊢; omega
      · left; apply Fin.ext; simp only at hu ⊢; omega)
    hb
  intro w
  constructor
  · intro hw
    rcases key w hw with rfl | rfl
    · left; simp only [a]; omega
    · right; rfl
  · intro hw
    exact le_step k _ ((hv w).mpr hw)

/-- After `i + 2` rounds the vertices `4 + i, …, k - 2 - i` have exactly their two
path-neighbours. -/
theorem Bg_mid (hk : 6 ≤ k) :
    ∀ i (v : Fin k), 4 + i ≤ v.val → v.val + i + 2 ≤ k → Mid (proc k (Bg k) (i + 2)) v := by
  intro i
  induction i with
  | zero =>
    intro v h4 h
    change Mid (proc k (Bg k) (1 + 1)) v
    rw [proc_succ]
    have hv := Bg_mid_one hk v (by omega) (by omega)
    have ha := Bg_mid_one hk ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega)
    by_cases hlast : v.val + 2 < k
    · refine mid_step (by omega) (by omega) (by omega) ⟨v.val + 2, hlast⟩ hv ha (fun u hu => ?_)
      have hb := Bg_mid_one hk ⟨v.val + 1, by omega⟩ (by simp only; omega) (by simp only; omega)
      rw [hb u] at hu
      rcases hu with hu | hu
      · left; apply Fin.ext; simp only at hu ⊢; omega
      · right; apply Fin.ext; simp only at hu ⊢; omega
    · refine mid_step (by omega) (by omega) (by omega) ⟨0, by omega⟩ hv ha (fun u hu => ?_)
      have hu' := u.isLt
      rw [Bg_one_adj hk, Bg_adj] at hu
      simp only at hu
      rcases (by omega : u.val = v.val ∨ u.val = 0) with h' | h'
      · left; exact Fin.ext h'
      · right; exact Fin.ext h'
  | succ i ih =>
    intro v h4 h
    change Mid (proc k (Bg k) (i + 2 + 1)) v
    rw [proc_succ]
    have hv := ih v (by omega) (by omega)
    have ha := ih ⟨v.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega)
    have hb := ih ⟨v.val + 1, by omega⟩ (by simp only; omega) (by simp only; omega)
    refine mid_step (by omega) (by omega) (by omega) ⟨v.val + 2, by omega⟩ hv ha (fun u hu => ?_)
    rw [hb u] at hu
    rcases hu with hu | hu
    · left; apply Fin.ext; simp only at hu ⊢; omega
    · right; apply Fin.ext; simp only at hu ⊢; omega

/-- **The slow pair.** The two neighbours `k/2`, `k/2 + 2` of the vertex opposite the chord are
not adjacent after `k/2` rounds. -/
theorem Bg_slow (hk : 6 ≤ k) (hke : k % 2 = 0) :
    ∀ j, j ≤ k / 2 →
      ¬ (proc k (Bg k) j).Adj ⟨k / 2, by omega⟩ ⟨k / 2 + 2, by omega⟩ := by
  have hV : Fintype.card (Fin k) = k := Fintype.card_fin k
  intro j
  induction j with
  | zero =>
    intro _
    rw [proc_zero, Bg_adj]
    simp only
    omega
  | succ j ih =>
    intro hj
    rcases j with _ | j'
    · rw [Bg_one_adj hk, Bg_adj]
      simp only
      omega
    · let c : Fin k := ⟨k / 2 + 1, by omega⟩
      have hc : c.val = k / 2 + 1 := rfl
      have hmid : Mid (proc k (Bg k) (j' + 1)) c := by
        rcases j' with _ | i
        · exact Bg_mid_one hk c (by rw [hc]; omega) (by rw [hc]; omega)
        · exact Bg_mid hk i c (by rw [hc]; omega) (by rw [hc]; omega)
      rw [proc_succ]
      refine C0a (by omega) hV (v := c) (a := ⟨k / 2, by omega⟩) (b := ⟨k / 2 + 2, by omega⟩)
        ((hmid _).mpr (Or.inl (show k / 2 + 1 = k / 2 + 1 from rfl)))
        ((hmid _).mpr (Or.inr (show k / 2 + 1 + 1 = k / 2 + 2 from rfl))) (fun w hw => ?_)
        (ih (by omega))
      rw [hmid w, hc] at hw
      rcases hw with hw | hw
      · left; apply Fin.ext; simp only; omega
      · right; apply Fin.ext; simp only; omega

/-- After round 1 the graph contains `J(k,2)`. -/
theorem Jg_le_Bg_one (hk : 6 ≤ k) : Jg k 2 ≤ proc k (Bg k) 1 := by
  intro p q h
  have hk0 : 0 < k := by omega
  have hp := p.isLt
  have hq := q.isLt
  rw [Bg_one_adj hk, Bg_adj]
  obtain ⟨hne, h⟩ := h
  have hne' : p.val ≠ q.val := fun e => hne (Fin.ext e)
  have key : ∀ a b : Fin k, ((b.val : ℤ) - a.val) % k = 1 →
      b.val = a.val + 1 ∨ (a.val + 1 = k ∧ b.val = 0) := by
    intro a b h
    have ha := a.isLt
    have hb := b.isLt
    by_cases hab : a.val < b.val
    · have e := emod_inj hk0 (lo := 0) (x := (b.val : ℤ) - a.val) (y := 1) (by omega) (by omega)
        (by omega) (by omega) (by rw [h, Int.emod_eq_of_lt (by omega) (by omega)])
      omega
    · have e := emod_inj hk0 (lo := -(k : ℤ) + 1) (x := (b.val : ℤ) - a.val) (y := 1 - k)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [h, show (1 : ℤ) - k = 1 + k * (-1) by ring, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (by omega) (by omega)])
      omega
  rcases h with h | h | h | h
  · have := key p q h; omega
  · have := key q p h; omega
  · omega
  · omega

/-- After `k/2 + 1` rounds the graph is complete. -/
theorem Bg_top (hk : 6 ≤ k) (hke : k % 2 = 0) : proc k (Bg k) (k / 2 + 1) = ⊤ := by
  apply top_le_iff.mp
  have h1 := proc_le_proc (k := k) (Jg_le_Bg_one hk) (k / 2)
  have e := chord_theorem_even hk hke (j := 2) le_rfl rfl (by omega)
  rw [show (k - 2) / 2 + 1 = k / 2 by omega] at e
  unfold JJ at e
  rw [e, proc_proc] at h1
  exact h1

/-- **Proposition E5.** For even `k ≥ 6` the path with an inner chord has running time exactly
`k/2 + 1`. -/
theorem runTime_Bg (hk : 6 ≤ k) (hke : k % 2 = 0) : runTime k (Bg k) = k / 2 + 1 := by
  apply le_antisymm (orderk_le_even hk hke _ (Fintype.card_fin k))
  have := lt_runTime_of_adj (Bg_slow hk hke (k / 2) le_rfl)
    (by rw [Bg_top hk hke]; simp only [top_adj, ne_eq, Fin.mk.injEq]; omega)
  omega

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {k : ℕ}

/-- `M_{C_k}(n) ≥ k/2 + 1` for every even `k ≥ 6` and every `n ≥ k`. -/
theorem solution {n : ℕ} (hk : 6 ≤ k) (hke : k % 2 = 0) (hkn : k ≤ n) :
    k / 2 + 1 ≤ maxRunTime k n := by
  have h := runTime_le_maxRunTime k ((Bg k).map (Fin.castLEEmb hkn))
  rw [runTime_map, runTime_Bg hk hke] at h
  exact h
