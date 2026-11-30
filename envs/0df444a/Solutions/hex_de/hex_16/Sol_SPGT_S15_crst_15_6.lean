-- Prove2me | solution 1 for SPGT.S15.crst_15_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:46:04.097937+00:00
-- url     : https://prove2.me/submissions/597034ce-b76c-4e65-85e8-4d2054006285

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Theorems.hex_d3.hex_70.Thm_SPGT_S15_crst_15_4
import Theorems.hex_0a.hex_9e.Thm_SPGT_S15_crst_15_5
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem isHole_of_IHole {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) :
    IsHole H ((List.range m).map c) := by
  unfold StrongPerfectGraph.Main.IsHole
  refine ⟨by simpa using h.four, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ (List.nodup_range)
    intro x hx y hy hxy
    exact h.inj x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    rw [h.adj i j hi hj, succ_mod_eq' hi, succ_mod_eq' hj]
    split_ifs <;> omega
theorem cyc_range_map (c : ℕ → V) (m i t : ℕ) (hm : 0 < m) :
    cyc ((List.range m).map c) i t = some (c ((i + t) % m)) := by
  unfold cyc
  simp only [List.length_map, List.length_range]
  rw [List.getElem?_map, List.getElem?_range (Nat.mod_lt _ hm)]
  rfl
theorem mem_range_map {c : ℕ → V} {m : ℕ} {v : V} :
    v ∈ (List.range m).map c ↔ ∃ t, t < m ∧ c t = v := by
  simp [List.mem_map, List.mem_range]
theorem link_triangle {G : SimpleGraph V} (hB : IsBerge G) (v : V) (p : Fin 3 → ℕ → V)
    (k : Fin 3 → ℕ) (hp : ∀ i, IP G (p i) (k i)) (hv : ∀ i t, t ≤ k i → v ≠ p i t)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j → p i s ≠ p j t)
    (hedge : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j →
      (G.Adj (p i s) (p j t) ↔ (s = 0 ∧ t = 0)))
    (hnb : ∀ i, ∃ t, t ≤ k i ∧ G.Adj v (p i t)) :
    ∃ i j, i ≠ j ∧ G.Adj v (p i 0) ∧ G.Adj v (p j 0) := by
  classical
  have hmin : ∀ i, ∃ t, t ≤ k i ∧ G.Adj v (p i t) ∧ ∀ s, s < t → ¬ G.Adj v (p i s) := by
    intro i
    obtain ⟨w, -, hw1, hw2, hw3⟩ := exists_min (P := fun t => t ≤ k i ∧ G.Adj v (p i t))
      (i := 0) (j := k i) (by obtain ⟨t, ht, ha⟩ := hnb i; exact ⟨t, by omega, ht, ⟨ht, ha⟩⟩)
    exact ⟨w, hw2.1, hw2.2, fun s hs ha => hw3 s (by omega) hs ⟨by omega, ha⟩⟩
  choose t ht hta htm using hmin
  have key : ∀ i j, i ≠ j → t i % 2 = t j % 2 → G.Adj v (p i 0) ∧ G.Adj v (p j 0) := by
    intro i j hij hpar
    by_cases h00 : t i = 0 ∧ t j = 0
    · exact ⟨by simpa [h00.1] using hta i, by simpa [h00.2] using hta j⟩
    exfalso
    have hti := ht i
    have htj := ht j
    have hrev := (hp i).sub 0 (t i) (Nat.zero_le _) (ht i) |>.rev
    have hpj := (hp j).sub 0 (t j) (Nat.zero_le _) (ht j)
    simp only [Nat.zero_add, Nat.sub_zero] at hrev hpj
    have happ := IP.append hrev hpj
      (fun s u hs hu => hdisj i j hij _ _ (by omega) (by omega))
      (fun s u hs hu => by
        rw [hedge i j hij _ _ (by omega) (by omega)]
        omega)
    have := apex_even hB.1 happ (by omega) v
      (fun s hs => by
        by_cases h1 : s ≤ t i
        · rw [app_le h1]; exact hv i _ (by omega)
        · rw [app_gt (by omega)]; exact hv j _ (by omega))
      (by rw [app_le (Nat.zero_le _)]; simpa using hta i)
      (by
        rw [app_gt (by omega)]
        have : t i + t j + 1 - t i - 1 = t j := by omega
        rw [this]; exact hta j)
      (fun s h1 h2 => by
        by_cases h3 : s ≤ t i
        · rw [app_le h3]; exact htm i _ (by omega)
        · rw [app_gt (by omega)]; exact htm j _ (by omega))
    rw [Nat.even_iff] at this
    omega
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  by_cases e1 : t 0 % 2 = t 1 % 2
  · exact ⟨0, 1, h01, key 0 1 h01 e1⟩
  by_cases e2 : t 0 % 2 = t 2 % 2
  · exact ⟨0, 2, h02, key 0 2 h02 e2⟩
  exact ⟨1, 2, h12, key 1 2 h12 (by omega)⟩
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
def cons (z : V) (q : ℕ → V) : ℕ → V := fun t => if t = 0 then z else q (t - 1)
@[simp] theorem cons_zero (z : V) (q : ℕ → V) : cons z q 0 = z := by simp [cons]
@[simp] theorem cons_succ (z : V) (q : ℕ → V) (t : ℕ) : cons z q (t + 1) = q t := by simp [cons]
theorem _root_.SPGT.RR.IP.zero' (H : SimpleGraph V) (p : ℕ → V) : IP H p 0 :=
  ⟨fun i j hi hj _ => by omega, fun i j hi hj => by
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst_vars
    simp⟩
theorem _root_.SPGT.RR.IP.mono_len {H : SimpleGraph V} {p : ℕ → V} {k k' : ℕ} (h : IP H p k) (hk : k' ≤ k) :
    IP H p k' :=
  ⟨fun i j hi hj hij => h.inj i j (by omega) (by omega) hij,
   fun i j hi hj => h.adj i j (by omega) (by omega)⟩
theorem _root_.SPGT.RR.IP.revsub {H : SimpleGraph V} {p : ℕ → V} {k : ℕ} (h : IP H p k) {j : ℕ} (hj : j ≤ k) :
    IP H (fun t => p (j - t)) j :=
  ⟨fun a b ha hb hab => by
    have := h.inj (j - a) (j - b) (by omega) (by omega) hab
    omega,
   fun a b ha hb => by
    rw [h.adj (j - a) (j - b) (by omega) (by omega)]
    omega⟩
theorem _root_.SPGT.RR.IP.cons' {H : SimpleGraph V} {q : ℕ → V} {l : ℕ} (h : IP H q l) (z : V)
    (hz : ∀ t, t ≤ l → z ≠ q t) (ha : ∀ t, t ≤ l → (H.Adj z (q t) ↔ t = 0)) :
    IP H (cons z q) (l + 1) := by
  refine ⟨fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
  · rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · simp only [cons_zero, cons_succ] at hij
      exact absurd hij (hz j (by omega))
    · simp only [cons_zero, cons_succ] at hij
      exact absurd hij.symm (hz i (by omega))
    · simp only [cons_succ] at hij
      have := h.inj i j (by omega) (by omega) hij
      omega
  · rcases i with _ | i <;> rcases j with _ | j
    · simp
    · simp only [cons_zero, cons_succ]
      rw [ha j (by omega)]
      omega
    · simp only [cons_zero, cons_succ]
      rw [SimpleGraph.adj_comm, ha i (by omega)]
      omega
    · simp only [cons_succ]
      rw [h.adj i j (by omega) (by omega)]
      omega
theorem consec_or_even {G : SimpleGraph V} (hB : IsBerge G) {p : ℕ → V} {k : ℕ} (hp : IP G p k)
    {z : V} (hz : ∀ t, t ≤ k → z ≠ p t) :
    ∀ n i j, j - i = n → i ≤ j → j ≤ k → G.Adj z (p i) → G.Adj z (p j) →
      (∃ s, i ≤ s ∧ s < j ∧ G.Adj z (p s) ∧ G.Adj z (p (s + 1))) ∨ Even (j - i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro i j hn hij hjk hi hj
  by_cases hij' : i = j
  · subst hij'; right; simp
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := exists_max (P := fun t => G.Adj z (p t)) (i := i)
    (j := j - 1) ⟨i, le_rfl, by omega, hi⟩
  by_cases hsj : s + 1 = j
  · left
    exact ⟨s, hs1, by omega, hs3, by rw [hsj]; exact hj⟩
  have he := seg_even hB hp hz (i := s) (j := j) (by omega) hjk hs3 hj
    (fun t h1 h2 => hs4 t h1 (by omega))
  rcases IH (s - i) (by omega) i s rfl hs1 (by omega) hi hs3 with h | h
  · left
    obtain ⟨s', h1, h2, h3, h4⟩ := h
    exact ⟨s', h1, by omega, h3, h4⟩
  · right
    obtain ⟨u, hu⟩ := he
    obtain ⟨w, hw⟩ := h
    exact ⟨u + w, by omega⟩
theorem reach_seg {G : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (T : Finset V) :
    ∀ d i, i + d ≤ ℓ → (∀ t, i ≤ t → t ≤ i + d → q t ∈ T) →
      (Hgraph G T).Reachable (q i) (q (i + d)) := by
  intro d
  induction d with
  | zero => intro i _ _; exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    intro i hd hT
    refine (ih i (by omega) (fun t h1 h2 => hT t h1 (by omega))).trans ?_
    refine SimpleGraph.Adj.reachable ?_
    refine ⟨?_, hT _ (by omega) (by omega), hT _ (by omega) (by omega)⟩
    rw [hq.adj _ _ (by omega) (by omega)]
    omega
theorem reach_seg' {G : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (T : Finset V)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ ℓ) (hT : ∀ t, i ≤ t → t ≤ j → q t ∈ T) :
    (Hgraph G T).Reachable (q i) (q j) := by
  have := reach_seg hq T (j - i) i (by omega) (fun t h1 h2 => hT t h1 (by omega))
  rwa [Nat.add_sub_cancel' hij] at this
theorem AC_compl_iff {G : SimpleGraph V} {X : Finset V} :
    AC Gᶜ X ↔ X.Nonempty ∧ ∀ a ∈ X, ∀ b ∈ X, (Hgraph G X).Reachable a b := by
  unfold AC
  rw [compl_compl]
theorem comp_exists [DecidableEq V] (G : SimpleGraph V) (T : Finset V) {u : V} (hu : u ∈ T) :
    ∃ K : Finset V, K ⊆ T ∧ AC Gᶜ K ∧ ∀ v ∈ T, (Hgraph G T).Reachable u v → v ∈ K := by
  classical
  let K := T.filter (fun v => (Hgraph G T).Reachable u v)
  have hK : ∀ v, (Hgraph G T).Reachable u v → (Hgraph G K).Reachable u v := by
    intro v h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail hab hbc ih =>
      rename_i b c
      have hbK : b ∈ K := Finset.mem_filter.mpr ⟨hbc.2.1,
        (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hab⟩
      have hcK : c ∈ K := Finset.mem_filter.mpr ⟨hbc.2.2,
        ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr hab).trans hbc.reachable⟩
      exact ih.trans (SimpleGraph.Adj.reachable ⟨hbc.1, hbK, hcK⟩)
  refine ⟨K, Finset.filter_subset _ _, ?_, fun v hv h => Finset.mem_filter.mpr ⟨hv, h⟩⟩
  rw [AC_compl_iff]
  refine ⟨⟨u, Finset.mem_filter.mpr ⟨hu, SimpleGraph.Reachable.refl _⟩⟩, fun a ha b hb => ?_⟩
  exact (hK a (Finset.mem_filter.mp ha).2).symm.trans (hK b (Finset.mem_filter.mp hb).2)
theorem mem_L {p : ℕ → V} {k : ℕ} {x : V} : x ∈ (List.range (k + 1)).map p ↔ ∃ t, t ≤ k ∧ p t = x := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
theorem head_L (p : ℕ → V) (k : ℕ) : ((List.range (k + 1)).map p).head? = some (p 0) := by
  rw [List.head?_map, List.head?_range]
  rfl
theorem last_L (p : ℕ → V) (k : ℕ) : ((List.range (k + 1)).map p).getLast? = some (p k) := by
  rw [List.getLast?_map, List.getLast?_range]
  rfl
theorem pair_ok {G : SimpleGraph V} {p p' : ℕ → V} {k k' : ℕ} (h : IP G p k) (h' : IP G p' k')
    (e : ∀ s t, s ≤ k → t ≤ k' → (G.Adj (p s) (p' t) ↔ (s = 0 ∧ t = 0) ∨ (s = k ∧ t = k'))) :
    ∀ x ∈ (List.range (k + 1)).map p, ∀ y ∈ (List.range (k' + 1)).map p',
      (G.Adj x y ↔ (((List.range (k + 1)).map p).head? = some x ∧
          ((List.range (k' + 1)).map p').head? = some y) ∨
        (((List.range (k + 1)).map p).getLast? = some x ∧
          ((List.range (k' + 1)).map p').getLast? = some y)) := by
  intro x hx y hy
  obtain ⟨s, hs, rfl⟩ := mem_L.mp hx
  obtain ⟨t, ht, rfl⟩ := mem_L.mp hy
  rw [head_L, head_L, last_L, last_L, e s t hs ht]
  simp only [Option.some.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h.inj _ _ (Nat.zero_le _) hs h1 |>.symm, h'.inj _ _ (Nat.zero_le _) ht h2 |>.symm⟩
    · exact Or.inr ⟨h.inj _ _ le_rfl hs h1 |>.symm, h'.inj _ _ le_rfl ht h2 |>.symm⟩
theorem prism3 {G : SimpleGraph V} (hLP : ¬ ContainsLongPrism G) {p0 p1 p2 : ℕ → V}
    {k0 k1 k2 : ℕ} (h0 : IP G p0 k0) (h1 : IP G p1 k1) (h2 : IP G p2 k2) (hk0 : 1 ≤ k0)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (d01 : ∀ s t, s ≤ k0 → t ≤ k1 → p0 s ≠ p1 t) (d02 : ∀ s t, s ≤ k0 → t ≤ k2 → p0 s ≠ p2 t)
    (d12 : ∀ s t, s ≤ k1 → t ≤ k2 → p1 s ≠ p2 t)
    (e01 : ∀ s t, s ≤ k0 → t ≤ k1 → (G.Adj (p0 s) (p1 t) ↔ (s = 0 ∧ t = 0) ∨ (s = k0 ∧ t = k1)))
    (e02 : ∀ s t, s ≤ k0 → t ≤ k2 → (G.Adj (p0 s) (p2 t) ↔ (s = 0 ∧ t = 0) ∨ (s = k0 ∧ t = k2)))
    (e12 : ∀ s t, s ≤ k1 → t ≤ k2 → (G.Adj (p1 s) (p2 t) ↔ (s = 0 ∧ t = 0) ∨ (s = k1 ∧ t = k2))) :
    k0 = 1 ∧ k1 = 1 ∧ k2 = 1 := by
  have sym : ∀ {p p' : ℕ → V} {k k' : ℕ},
      (∀ s t, s ≤ k → t ≤ k' → (G.Adj (p s) (p' t) ↔ (s = 0 ∧ t = 0) ∨ (s = k ∧ t = k'))) →
      (∀ s t, s ≤ k' → t ≤ k → (G.Adj (p' s) (p t) ↔ (s = 0 ∧ t = 0) ∨ (s = k' ∧ t = k))) := by
    intro p p' k k' e s t hs ht
    rw [SimpleGraph.adj_comm, e t s ht hs]
    tauto
  have dsym : ∀ {p p' : ℕ → V} {k k' : ℕ}, (∀ s t, s ≤ k → t ≤ k' → p s ≠ p' t) →
      ∀ x ∈ (List.range (k' + 1)).map p', x ∉ (List.range (k + 1)).map p := by
    intro p p' k k' d x hx hx'
    obtain ⟨s, hs, rfl⟩ := mem_L.mp hx
    obtain ⟨t, ht, ht'⟩ := mem_L.mp hx'
    exact d t s ht hs ht'
  let P : Fin 3 → List V := ![(List.range (k0 + 1)).map p0, (List.range (k1 + 1)).map p1,
    (List.range (k2 + 1)).map p2]
  have hP : IsPrism G P := by
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact ⟨isInducedPath_of_IP h0, by simp [P]; omega⟩
      · exact ⟨isInducedPath_of_IP h1, by simp [P]; omega⟩
      · exact ⟨isInducedPath_of_IP h2, by simp [P]; omega⟩
    · have d10 := fun s t hs ht => (d01 t s ht hs).symm
      have d20 := fun s t hs ht => (d02 t s ht hs).symm
      have d21 := fun s t hs ht => (d12 t s ht hs).symm
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [P]
      · exact dsym d10
      · exact dsym d20
      · exact dsym d01
      · exact dsym d21
      · exact dsym d02
      · exact dsym d12
    · fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [P]
      · exact pair_ok h0 h1 e01
      · exact pair_ok h0 h2 e02
      · exact pair_ok h1 h0 (sym e01)
      · exact pair_ok h1 h2 e12
      · exact pair_ok h2 h0 (sym e02)
      · exact pair_ok h2 h1 (sym e12)
  by_contra hne
  apply hLP
  refine ⟨P, hP, ?_⟩
  by_cases a0 : k0 = 1
  · by_cases a1 : k1 = 1
    · exact ⟨2, by simp [P]; omega⟩
    · exact ⟨1, by simp [P]; omega⟩
  · exact ⟨0, by simp [P]; omega⟩
theorem link3 {G : SimpleGraph V} (hB : IsBerge G) (v : V) {p0 p1 p2 : ℕ → V}
    {k0 k1 k2 : ℕ} (h0 : IP G p0 k0) (h1 : IP G p1 k1) (h2 : IP G p2 k2)
    (hv0 : ∀ t, t ≤ k0 → v ≠ p0 t) (hv1 : ∀ t, t ≤ k1 → v ≠ p1 t)
    (hv2 : ∀ t, t ≤ k2 → v ≠ p2 t)
    (d01 : ∀ s t, s ≤ k0 → t ≤ k1 → p0 s ≠ p1 t) (d02 : ∀ s t, s ≤ k0 → t ≤ k2 → p0 s ≠ p2 t)
    (d12 : ∀ s t, s ≤ k1 → t ≤ k2 → p1 s ≠ p2 t)
    (e01 : ∀ s t, s ≤ k0 → t ≤ k1 → (G.Adj (p0 s) (p1 t) ↔ (s = 0 ∧ t = 0)))
    (e02 : ∀ s t, s ≤ k0 → t ≤ k2 → (G.Adj (p0 s) (p2 t) ↔ (s = 0 ∧ t = 0)))
    (e12 : ∀ s t, s ≤ k1 → t ≤ k2 → (G.Adj (p1 s) (p2 t) ↔ (s = 0 ∧ t = 0)))
    (n0 : ∃ t, t ≤ k0 ∧ G.Adj v (p0 t)) (n1 : ∃ t, t ≤ k1 ∧ G.Adj v (p1 t))
    (n2 : ∃ t, t ≤ k2 ∧ G.Adj v (p2 t)) :
    (G.Adj v (p0 0) ∧ G.Adj v (p1 0)) ∨ (G.Adj v (p0 0) ∧ G.Adj v (p2 0)) ∨
      (G.Adj v (p1 0) ∧ G.Adj v (p2 0)) := by
  have sym : ∀ {p p' : ℕ → V} {k k' : ℕ},
      (∀ s t, s ≤ k → t ≤ k' → (G.Adj (p s) (p' t) ↔ (s = 0 ∧ t = 0))) →
      (∀ s t, s ≤ k' → t ≤ k → (G.Adj (p' s) (p t) ↔ (s = 0 ∧ t = 0))) := by
    intro p p' k k' e s t hs ht
    rw [SimpleGraph.adj_comm, e t s ht hs]
    tauto
  have d10 := fun s t hs ht => (d01 t s ht hs).symm
  have d20 := fun s t hs ht => (d02 t s ht hs).symm
  have d21 := fun s t hs ht => (d12 t s ht hs).symm
  obtain ⟨i, j, hij, hi, hj⟩ := link_triangle hB v ![p0, p1, p2] ![k0, k1, k2]
    (fun i => by fin_cases i <;> simpa)
    (fun i t ht => by fin_cases i <;> simp at ht ⊢ <;> [exact hv0 t ht; exact hv1 t ht; exact hv2 t ht])
    (fun i j hij s t hs ht => by
      fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢ <;> (first | exact d01 s t hs ht | exact d02 s t hs ht | exact d12 s t hs ht | exact d10 s t hs ht | exact d20 s t hs ht | exact d21 s t hs ht))
    (fun i j hij s t hs ht => by
      fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢ <;> (first | exact e01 s t hs ht | exact e02 s t hs ht | exact e12 s t hs ht | exact sym e01 s t hs ht | exact sym e02 s t hs ht | exact sym e12 s t hs ht))
    (fun i => by fin_cases i <;> simpa)
  fin_cases i <;> fin_cases j <;> simp at hij hi hj <;> tauto
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem hgraph_induce {H : SimpleGraph V} {T : Finset V} {u v : V} (hu : u ∈ T) (hv : v ∈ T)
    (h : (Hgraph H T).Reachable u v) :
    (H.induce (T : Set V)).Reachable ⟨u, Finset.mem_coe.mpr hu⟩ ⟨v, Finset.mem_coe.mpr hv⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail hab hbc ih =>
    rename_i b c
    exact (ih hbc.2.1).trans (SimpleGraph.Adj.reachable (by simpa using hbc.1))
theorem reach_of_isConn {H : SimpleGraph V} {S : Set V} {T : Finset V} (hST : ∀ v, v ∈ T ↔ v ∈ S)
    (h : IsConnectedSet H S) : ∀ u ∈ T, ∀ v ∈ T, (Hgraph H T).Reachable u v := by
  intro u hu v hv
  have hr := h u ((hST u).mp hu) v ((hST v).mp hv)
  let f : H.induce S →g Hgraph H T :=
    ⟨fun x => x.1, fun {x y} hxy => ⟨hxy, (hST _).mpr x.2, (hST _).mpr y.2⟩⟩
  exact hr.map f
theorem isConn_of_reach {H : SimpleGraph V} {T : Finset V}
    (h : ∀ u ∈ T, ∀ v ∈ T, (Hgraph H T).Reachable u v) : IsConnectedSet H (T : Set V) := by
  intro u hu v hv
  exact hgraph_induce (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv)
    (h u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv))
theorem isConn_of_AC {G : SimpleGraph V} {X : Finset V} (hX : AC G X) :
    IsConnectedSet Gᶜ (X : Set V) := isConn_of_reach hX.2
theorem AC_pair [DecidableEq V] {G : SimpleGraph V} {y1 y2 : V} (hne : y1 ≠ y2)
    (hn : ¬ G.Adj y1 y2) : AC G {y1, y2} := by
  refine ⟨⟨y1, by simp⟩, fun u hu v hv => ?_⟩
  have e : (Hgraph Gᶜ {y1, y2}).Adj y1 y2 := ⟨⟨hne, hn⟩, by simp, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact e.reachable
  · exact e.reachable.symm
  · exact SimpleGraph.Reachable.refl _
theorem comp_exists' [DecidableEq V] (G : SimpleGraph V) (T : Finset V) {u : V} (hu : u ∈ T) :
    ∃ K : Finset V, K ⊆ T ∧ u ∈ K ∧ AC Gᶜ K ∧
      (∀ v ∈ T, (Hgraph G T).Reachable u v → v ∈ K) ∧ (∀ v ∈ K, (Hgraph G T).Reachable u v) := by
  classical
  let K := T.filter (fun v => (Hgraph G T).Reachable u v)
  have hK : ∀ v, (Hgraph G T).Reachable u v → (Hgraph G K).Reachable u v := by
    intro v h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail hab hbc ih =>
      rename_i b c
      have hbK : b ∈ K := Finset.mem_filter.mpr ⟨hbc.2.1,
        (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hab⟩
      have hcK : c ∈ K := Finset.mem_filter.mpr ⟨hbc.2.2,
        ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr hab).trans hbc.reachable⟩
      exact ih.trans (SimpleGraph.Adj.reachable ⟨hbc.1, hbK, hcK⟩)
  refine ⟨K, Finset.filter_subset _ _, Finset.mem_filter.mpr ⟨hu, SimpleGraph.Reachable.refl _⟩,
    ?_, fun v hv h => Finset.mem_filter.mpr ⟨hv, h⟩, fun v hv => (Finset.mem_filter.mp hv).2⟩
  rw [AC_compl_iff]
  refine ⟨⟨u, Finset.mem_filter.mpr ⟨hu, SimpleGraph.Reachable.refl _⟩⟩, fun a ha b hb => ?_⟩
  exact (hK a (Finset.mem_filter.mp ha).2).symm.trans (hK b (Finset.mem_filter.mp hb).2)
theorem get_rm {c : ℕ → V} {m i : ℕ} {v : V} :
    ((List.range m).map c)[i]? = some v ↔ i < m ∧ c i = v := by
  rw [List.getElem?_map]
  by_cases h : i < m
  · rw [List.getElem?_range h]; simp [h]
  · rw [List.getElem?_eq_none (by simpa using h)]; simp [h]
def hc172 (a0 b0 : V) (p : ℕ → V) (ℓ : ℕ) : ℕ → V := app (cons a0 p) (ℓ + 1) (fun _ => b0)
theorem hc172_zero (a0 b0 : V) (p : ℕ → V) (ℓ : ℕ) : hc172 a0 b0 p ℓ 0 = a0 := by
  simp [hc172, app_le]
theorem hc172_succ (a0 b0 : V) (p : ℕ → V) {ℓ t : ℕ} (ht : t ≤ ℓ) :
    hc172 a0 b0 p ℓ (t + 1) = p t := by
  rw [hc172, app_le (by omega), cons_succ]
theorem hc172_last (a0 b0 : V) (p : ℕ → V) (ℓ : ℕ) : hc172 a0 b0 p ℓ (ℓ + 2) = b0 := by
  rw [hc172, app_gt (by omega)]
theorem ihole172 {G : SimpleGraph V} {a0 b0 : V} {p : ℕ → V} {ℓ : ℕ} (hp : IP G p ℓ)
    (hℓ : 1 ≤ ℓ) (hab : G.Adj a0 b0) (ha0 : ∀ t, t ≤ ℓ → (G.Adj a0 (p t) ↔ t = 0))
    (hb0 : ∀ t, t ≤ ℓ → (G.Adj b0 (p t) ↔ t = ℓ)) (hpa : ∀ t, t ≤ ℓ → p t ≠ a0 ∧ p t ≠ b0) :
    IHole G (hc172 a0 b0 p ℓ) (ℓ + 3) := by
  have h1 : IP G (cons a0 p) (ℓ + 1) := hp.cons' a0 (fun t ht h => (hpa t ht).1 h.symm) ha0
  have := hole_of_append h1 (IP.single G b0) (fun i j hi hj => ?_) (fun i j hi hj => ?_) (by omega)
  · simpa [hc172] using this
  · rcases i with _ | i
    · simp only [cons_zero]; exact hab.ne
    · simp only [cons_succ]; exact (hpa i (by omega)).2
  · have hj0 : j = 0 := by omega
    subst hj0
    rcases i with _ | i
    · simp only [cons_zero]; simp [hab]
    · simp only [cons_succ]
      rw [SimpleGraph.adj_comm, hb0 i (by omega)]
      simp only [and_true]
      omega
theorem lemW {G : SimpleGraph V} (hB : IsBerge G) (hOW : ¬ ContainsOddWheel G) {X : Finset V}
    (hX : AC G X) {a0 b0 : V} {p : ℕ → V} {ℓ : ℕ} (hp : IP G p ℓ) (hℓ : 1 ≤ ℓ)
    (hab : G.Adj a0 b0) (ha0 : ∀ t, t ≤ ℓ → (G.Adj a0 (p t) ↔ t = 0))
    (hb0 : ∀ t, t ≤ ℓ → (G.Adj b0 (p t) ↔ t = ℓ)) (hpa : ∀ t, t ≤ ℓ → p t ≠ a0 ∧ p t ≠ b0)
    (hpX : ∀ t, t ≤ ℓ → p t ∉ X) (hc0 : XC G X a0) (hc1 : XC G X b0)
    (hn0 : ¬ XC G X (p 0)) (hnl : ¬ XC G X (p ℓ)) (hm : ∃ t, t ≤ ℓ ∧ XC G X (p t)) : False := by
  obtain ⟨t, ht, htc⟩ := hm
  obtain ⟨t1, -, ht1l, ht1a, ht1m⟩ := exists_min (P := fun s => XC G X (p s)) (i := 0) (j := ℓ)
    ⟨t, by omega, ht, htc⟩
  obtain ⟨t2, -, ht2l, ht2a, ht2m⟩ := exists_max (P := fun s => XC G X (p s)) (i := 0) (j := ℓ)
    ⟨t, by omega, ht, htc⟩
  have ht1t : t1 ≤ t := by
    by_contra h; exact ht1m t (by omega) (by omega) htc
  have ht2t : t ≤ t2 := by
    by_contra h; exact ht2m t (by omega) ht htc
  have ht1 : 1 ≤ t1 := by
    by_contra h; have : t1 = 0 := by omega
    exact hn0 (this ▸ ht1a)
  have ht2 : t2 < ℓ := by
    by_contra h; have : t2 = ℓ := by omega
    exact hnl (this ▸ ht2a)
  have hr : IP G (pair2 b0 a0) 1 := by
    refine ⟨fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
    · interval_cases i <;> interval_cases j <;> simp_all
    · interval_cases i <;> interval_cases j <;> simp_all [hab.symm]
  have hH : IHole G (app (pair2 b0 a0) 1 p) (1 + ℓ + 2) := by
    refine hole_of_append hr hp (fun i j hi hj => ?_) (fun i j hi hj => ?_) (by omega)
    · interval_cases i
      · simpa using (hpa j hj).2.symm
      · simpa using (hpa j hj).1.symm
    · interval_cases i
      · simp only [pair2_zero]
        rw [hb0 j hj]
        simp
      · simp only [pair2_one]
        rw [ha0 j hj]
        simp
  have hev : Even (1 + ℓ + 2) := hH.even hB.1
  have hpc : ∀ s, s ≤ ℓ → cons a0 p (s + 1) = p s := fun s _ => cons_succ _ _ _
  have hP1 : IP G (cons a0 p) (t1 + 1) :=
    (hp.cons' a0 (fun s hs h => (hpa s hs).1 h.symm) ha0).mono_len (by omega)
  have e1 : Even (t1 + 1) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨s, hs0, hs1, hsa⟩ := corollary_2_1 hB hX hP1 hodd
      (fun i hi => by
        rcases i with _ | i
        · simpa using hc0.1
        · simpa using hpX i (by omega))
      (by simpa using hc0) (by simpa using ht1a)
      (by
        rintro ⟨i, hi, hi1, hi2⟩
        rw [cons_succ] at hi2
        by_cases hit : i < t1
        · exact ht1m i (by omega) hit hi2
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [cons_succ] at hi1
          exact ht1m j (by omega) (by omega) hi1) hc1
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [cons_succ, hb0 s' (by omega)] at hsa
    omega
  have hP2 : IP G (cons b0 (fun s => p (ℓ - s))) (ℓ - t2 + 1) :=
    ((hp.revsub (j := ℓ) le_rfl).cons' b0 (fun s hs h => (hpa (ℓ - s) (by omega)).2 h.symm)
      (fun s hs => by
        show G.Adj b0 (p (ℓ - s)) ↔ s = 0
        rw [hb0 _ (by omega)]; omega)).mono_len (by omega)
  have e2 : Even (ℓ - t2 + 1) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨s, hs0, hs1, hsa⟩ := corollary_2_1 hB hX hP2 hodd
      (fun i hi => by
        rcases i with _ | i
        · simpa using hc1.1
        · simpa using hpX (ℓ - i) (by omega))
      (by simpa using hc1)
      (by
        rw [cons_succ]
        show XC G X (p (ℓ - (ℓ - t2)))
        rw [show ℓ - (ℓ - t2) = t2 by omega]; exact ht2a)
      (by
        rintro ⟨i, hi, hi1, hi2⟩
        rw [cons_succ] at hi2
        by_cases hit : i + 1 < ℓ - t2 + 1
        · exact ht2m (ℓ - i) (by omega) (by omega) hi2
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [cons_succ] at hi1
          exact ht2m (ℓ - j) (by omega) (by omega) hi1) hc0
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [cons_succ] at hsa
    change G.Adj a0 (p (ℓ - s')) at hsa
    rw [ha0 _ (by omega)] at hsa
    omega
  have hodd : Odd (t2 - t1) := by
    rw [Nat.odd_iff]; rw [Nat.even_iff] at hev e1 e2; omega
  have hedge : ∃ s, s < t2 - t1 ∧ XC G X (p (t1 + s)) ∧ XC G X (p (t1 + (s + 1))) := by
    by_contra hno
    obtain ⟨s, hs0, hs1, hsa⟩ := corollary_2_1 hB hX (hp.sub t1 t2 (by omega) (by omega)) hodd
      (fun i hi => hpX _ (by omega)) (by simpa using ht1a)
      (by show XC G X (p (t1 + (t2 - t1))); rw [show t1 + (t2 - t1) = t2 by omega]; exact ht2a)
      hno hc1
    change G.Adj b0 (p (t1 + s)) at hsa
    rw [hb0 _ (by omega)] at hsa
    omega
  obtain ⟨s0, hs0, hs0a, hs0b⟩ := hedge
  set s := t1 + s0 with hsdef
  have hs3 : XC G X (p s) := hs0a
  have hs4 : XC G X (p (s + 1)) := by rw [hsdef, Nat.add_assoc]; exact hs0b
  have hℓ3 : 3 ≤ ℓ := by rw [Nat.even_iff] at hev; omega
  set c := app (pair2 b0 a0) 1 p with hc
  have c0 : c 0 = b0 := by rw [hc, app_le (by omega)]; simp
  have c1 : c 1 = a0 := by rw [hc, app_le (by omega)]; simp
  have c2 : ∀ u, c (u + 2) = p u := by
    intro u; rw [hc, app_gt (by omega)]; congr 1
  apply hOW
  refine ⟨(List.range (1 + ℓ + 2)).map c, (X : Set V), ?_⟩
  have hlen : ((List.range (1 + ℓ + 2)).map c).length = 1 + ℓ + 2 := by simp
  have hcyc : ∀ i u v, cyc ((List.range (1 + ℓ + 2)).map c) i u = some v →
      v = c ((i + u) % (1 + ℓ + 2)) := by
    intro i u v h
    rw [cyc_range_map c _ _ _ (by omega)] at h
    exact (Option.some.inj h).symm
  have hC : ∀ v, IsCompleteTo G v (X : Set V) ↔ ∀ x ∈ X, G.Adj v x := by
    intro v; simp [IsCompleteTo]
  have hCn : ∀ u, u ≤ ℓ → ¬ XC G X (p u) → ¬ IsCompleteTo G (p u) (X : Set V) := by
    intro u hu h h'
    exact h ⟨hpX u hu, (hC _).mp h'⟩
  have hedge0 : ∀ u, u ≤ 1 → ∀ v, cyc ((List.range (1 + ℓ + 2)).map c) 0 u = some v →
      IsCompleteTo G v (X : Set V) := by
    intro u hu v hv
    rw [hcyc _ _ _ hv, hC, Nat.mod_eq_of_lt (by omega)]
    interval_cases u
    · simpa [c0] using hc1.2
    · simpa [c1] using hc0.2
  refine ⟨isHole_of_IHole hH, by rw [hlen]; omega, ⟨hX.1.choose, hX.1.choose_spec⟩,
    isConn_of_AC hX, ?_, ?_, ?_⟩
  · intro v hv hvX
    obtain ⟨u, hu, rfl⟩ := mem_range_map.mp hv
    have hvX' : c u ∈ X := hvX
    rcases u with _ | _ | u
    · rw [c0] at hvX'; exact hc1.1 hvX'
    · rw [c1] at hvX'; exact hc0.1 hvX'
    · rw [c2] at hvX'; exact hpX u (by omega) hvX'
  · rw [hlen]
    have m1 : (0 + 1) % (1 + ℓ + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    have m2 : (s + 2 + 1) % (1 + ℓ + 2) = s + 3 := Nat.mod_eq_of_lt (by omega)
    refine ⟨0, s + 2, by omega, by omega, by omega, by rw [m1]; omega, by rw [m2]; omega,
      by rw [m1, m2]; omega, hedge0, ?_⟩
    intro u hu v hv
    rw [hcyc _ _ _ hv, hC, Nat.mod_eq_of_lt (by omega)]
    interval_cases u
    · rw [show s + 2 + 0 = s + 2 by rfl, c2]; exact hs3.2
    · rw [show s + 2 + 1 = (s + 1) + 2 by omega, c2]; exact hs4.2
  · rw [hlen]
    refine ⟨0, 1, by omega, odd_one, by omega, hedge0, ?_, ?_⟩
    · intro v hv
      rw [hcyc _ _ _ hv, Nat.mod_eq_of_lt (by omega),
        show 0 + (1 + ℓ + 2 - 1) = ℓ + 2 by omega, c2]
      exact hCn ℓ le_rfl hnl
    · intro v hv
      rw [hcyc _ _ _ hv, Nat.mod_eq_of_lt (by omega), show 0 + (1 + 1) = 0 + 2 by rfl, c2]
      exact hCn 0 (by omega) hn0
theorem endQ {G : SimpleGraph V} (hB : IsBerge G) {q : ℕ → V} {L : ℕ} (hq : IP G q L)
    (hL : 1 ≤ L) {yA yB c0 d0 : V}
    (hA0 : G.Adj yA (q 0)) (hAm : ∀ t, 0 < t → t ≤ L → ¬ G.Adj yA (q t))
    (hBL : G.Adj yB (q L)) (hBm : ∀ t, 0 < t → t < L → ¬ G.Adj yB (q t))
    (hAB : ¬ G.Adj yA yB) (hAB' : yA ≠ yB) (hc0A : G.Adj c0 yA)
    (hc0L : ∀ t, t ≤ L → (G.Adj c0 (q t) ↔ t = L))
    (hd0A : G.Adj d0 yA) (hd0B : G.Adj d0 yB) (hd0q : ∀ t, t ≤ L → ¬ G.Adj d0 (q t))
    (hqA : ∀ t, t ≤ L → q t ≠ yA) (hqB : ∀ t, t ≤ L → q t ≠ yB) (hqc : ∀ t, t ≤ L → q t ≠ c0)
    (hqd : ∀ t, t ≤ L → q t ≠ d0) (hdA : d0 ≠ yA) (hdB : d0 ≠ yB) :
    G.Adj yB (q 0) ∧ L = 1 := by
  have e1 : Even (L + 3) := close_even hB.1 hq hL (x := c0) (y := yA) hc0A hqc hqA hA0.symm
    ((hc0L L le_rfl).mpr rfl).symm (fun t ht h => by rw [SimpleGraph.adj_comm, hc0L t (by omega)] at h; omega)
    (fun t h1 h2 h => hAm t h1 h2 h.symm)
  have hB0 : G.Adj yB (q 0) := by
    by_contra hn
    have hw1 : IP G (cons yA q) (L + 1) := hq.cons' yA (fun t ht h => hqA t ht h.symm)
      (fun t ht => by
        constructor
        · intro h; by_contra h'; exact hAm t (by omega) ht h
        · rintro rfl; exact hA0)
    have hw := IP.append hw1 (IP.single G yB)
      (fun i j hi hj => by
        rcases i with _ | i
        · simpa using hAB'
        · simpa using hqB i (by omega))
      (fun i j hi hj => by
        have hj0 : j = 0 := by omega
        subst hj0
        rcases i with _ | i
        · simp only [cons_zero]; simp [hAB]
        · simp only [cons_succ]
          constructor
          · intro h
            rcases Nat.lt_or_ge i L with h' | h'
            · rcases Nat.eq_zero_or_pos i with h'' | h''
              · subst h''; exact absurd h.symm hn
              · exact absurd h.symm (hBm i h'' h')
            · exact ⟨by omega, trivial⟩
          · rintro ⟨h1, -⟩
            have : i = L := by omega
            subst this; exact hBL.symm)
    have e2 := apex_even hB.1 hw (by omega) d0
      (fun t ht => by
        by_cases h1 : t ≤ L + 1
        · rw [app_le h1]
          rcases t with _ | t
          · simpa using hdA
          · simpa using (hqd t (by omega)).symm
        · rw [app_gt (by omega)]; exact hdB)
      (by rw [app_le (by omega)]; simpa using hd0A)
      (by rw [app_gt (by omega)]; exact hd0B)
      (fun t h1 h2 => by
        rw [app_le (by omega)]
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        rw [cons_succ]; exact hd0q t' (by omega))
    rw [Nat.even_iff] at e1 e2
    omega
  refine ⟨hB0, ?_⟩
  by_contra hL1
  have e3 := apex_even hB.1 hq (by rw [Nat.even_iff] at e1; omega) yB
    (fun t ht h => hqB t ht h.symm) hB0 hBL (fun t h1 h2 => hBm t h1 h2)
  rw [Nat.even_iff] at e1 e3
  omega
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
def cadj (m i j : ℕ) : Prop := i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = m) ∨ (j = 0 ∧ i + 1 = m)
theorem IHole_of_isHole {H : SimpleGraph V} {L : List V} (h : IsHole H L) (d : V) :
    IHole H (fun t => L.getD t d) L.length := by
  obtain ⟨h4, hnd, hadj⟩ := h
  refine ⟨h4, fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
  · rw [getD_eq_getElem' d hi, getD_eq_getElem' d hj] at hij
    exact hnd.getElem_inj_iff.mp hij
  · rw [getD_eq_getElem' d hi, getD_eq_getElem' d hj]
    have := hadj ⟨i, hi⟩ ⟨j, hj⟩
    simp only [List.get_eq_getElem] at this
    rw [this, succ_mod_eq' hi, succ_mod_eq' hj]
    split_ifs <;> omega
theorem _root_.SPGT.RR.IHole.adj' {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) {i j : ℕ}
    (hi : i < m) (hj : j < m) : H.Adj (c i) (c j) ↔ cadj m i j := h.adj i j hi hj
theorem _root_.SPGT.RR.IHole.comp {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) (σ : ℕ → ℕ)
    (hσ : ∀ t, t < m → σ t < m) (hinj : ∀ s t, s < m → t < m → σ s = σ t → s = t)
    (hadj : ∀ s t, s < m → t < m → (cadj m (σ s) (σ t) ↔ cadj m s t)) :
    IHole H (fun t => c (σ t)) m :=
  ⟨h.four, fun i j hi hj hij => hinj i j hi hj (h.inj _ _ (hσ i hi) (hσ j hj) hij),
   fun i j hi hj => by rw [h.adj _ _ (hσ i hi) (hσ j hj)]; exact hadj i j hi hj⟩
def rotI (m i t : ℕ) : ℕ := if i + t < m then i + t else i + t - m
def refI (m i t : ℕ) : ℕ := if t ≤ i then i - t else i + m - t
theorem hole_start {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) {i j : ℕ}
    (hi : i < m) (hj : j < m) (hadj : H.Adj (c i) (c j)) :
    ∃ c' : ℕ → V, IHole H c' m ∧ c' 0 = c i ∧ c' 1 = c j ∧
      (∀ t, t < m → ∃ s, s < m ∧ c' t = c s) ∧ (∀ s, s < m → ∃ t, t < m ∧ c' t = c s) := by
  have h4 := h.four
  have ha := (h.adj' hi hj).mp hadj
  unfold cadj at ha
  by_cases hdir : j = i + 1 ∨ (i + 1 = m ∧ j = 0)
  · refine ⟨fun t => c (rotI m i t), h.comp _ (fun t ht => ?_) (fun s t hs ht hst => ?_)
      (fun s t hs ht => ?_), ?_, ?_, fun t ht => ⟨rotI m i t, ?_, rfl⟩, fun s hs => ?_⟩
    · unfold rotI; split_ifs <;> omega
    · unfold rotI at hst; split_ifs at hst <;> omega
    · unfold rotI cadj; split_ifs <;> omega
    · simp only [rotI]; split_ifs <;> first | rfl | omega
    · simp only [rotI]; congr 1; split_ifs <;> omega
    · unfold rotI; split_ifs <;> omega
    · refine ⟨if i ≤ s then s - i else s + m - i, by split_ifs <;> omega, ?_⟩
      simp only [rotI]; congr 1; split_ifs <;> omega
  · refine ⟨fun t => c (refI m i t), h.comp _ (fun t ht => ?_) (fun s t hs ht hst => ?_)
      (fun s t hs ht => ?_), ?_, ?_, fun t ht => ⟨refI m i t, ?_, rfl⟩, fun s hs => ?_⟩
    · unfold refI; split_ifs <;> omega
    · unfold refI at hst; split_ifs at hst <;> omega
    · unfold refI cadj; split_ifs <;> omega
    · simp [refI]
    · simp only [refI]; congr 1; split_ifs <;> omega
    · unfold refI; split_ifs <;> omega
    · refine ⟨if s ≤ i then i - s else i + m - s, by split_ifs <;> omega, ?_⟩
      simp only [refI]; congr 1; split_ifs <;> omega
theorem no_triangle {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) {a b d : ℕ}
    (ha : a < m) (hb : b < m) (hd : d < m) (h1 : H.Adj (c a) (c b)) (h2 : H.Adj (c a) (c d))
    (h3 : H.Adj (c b) (c d)) : False := by
  have h4 := h.four
  rw [h.adj' ha hb] at h1
  rw [h.adj' ha hd] at h2
  rw [h.adj' hb hd] at h3
  unfold cadj at h1 h2 h3
  omega
theorem mem_index {L : List V} {v : V} (hv : v ∈ L) (d : V) : ∃ t, t < L.length ∧ L.getD t d = v := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
  exact ⟨t, ht, getD_eq_getElem' d ht⟩
def ρDD : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4
  | Sum.inl 0 => Sum.inl 2
  | Sum.inl 1 => Sum.inl 3
  | Sum.inl 2 => Sum.inr 0
  | Sum.inl 3 => Sum.inr 1
  | Sum.inr 0 => Sum.inr 3
  | Sum.inr 1 => Sum.inr 2
  | Sum.inr 2 => Sum.inl 1
  | Sum.inr 3 => Sum.inl 0
theorem ρDD_inj : Function.Injective ρDD := by
  intro x y h
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp_all [ρDD]
theorem ρDD_adj : ∀ x y, (ρDD x ≠ ρDD y ∧ ¬ DDAdj (ρDD x) (ρDD y)) ↔ DDAdj x y := by
  intro x y
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [ρDD, DDAdj]
theorem noDD_compl {G : SimpleGraph V} (h : ¬ ContainsDoubleDiamond G) :
    ¬ ContainsDoubleDiamond Gᶜ := by
  rintro ⟨f, hf, hadj⟩
  apply h
  refine ⟨f ∘ ρDD, hf.comp ρDD_inj, fun x y => ?_⟩
  simp only [Function.comp]
  rw [← ρDD_adj x y]
  constructor
  · intro hxy
    refine ⟨fun he => G.loopless.irrefl _ (by rw [he] at hxy; exact hxy), fun hd => ?_⟩
    have := (hadj _ _).mpr hd
    exact this.2 hxy
  · rintro ⟨hne, hnd⟩
    by_contra hn
    exact hnd ((hadj _ _).mp ⟨fun he => hne (hf he), hn⟩)
theorem F6_compl {G : SimpleGraph V} (h : F6 G) : F6 Gᶜ := by
  obtain ⟨⟨⟨hB, hK1, hK2⟩, hL1, hL2⟩, hDD⟩ := h
  refine ⟨⟨⟨⟨hB.2, by rw [compl_compl]; exact hB.1⟩, hK2, by rw [compl_compl]; exact hK1⟩, hL2,
    by rw [compl_compl]; exact hL1⟩, noDD_compl hDD⟩
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem modc {a t m : ℕ} (h : a + t < 2 * m) :
    (a + t) % m = if a + t < m then a + t else a + t - m := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
theorem holeSeg {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (hc : IHole H c m) {a L : ℕ} (ha : a < m)
    (hL : L + 2 ≤ m) : IP H (fun t => c ((a + t) % m)) L := by
  refine ⟨fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
  · have := hc.inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hij
    rw [modc (by omega), modc (by omega)] at this
    split_ifs at this <;> omega
  · rw [hc.adj' (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), modc (a := a) (t := i) (by omega),
      modc (a := a) (t := j) (by omega)]
    unfold cadj
    split_ifs <;> omega
theorem segConn [DecidableEq V] {H : SimpleGraph V} {q : ℕ → V} {L : ℕ} (hq : IP H q L) (a b : ℕ)
    (hb : b ≤ L) : IsConnectedSet H (((Finset.Icc a b).image q : Finset V) : Set V) := by
  refine isConn_of_reach (fun u hu v hv => ?_)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
  rw [Finset.mem_Icc] at hi hj
  rcases le_total i j with h | h
  · exact reach_seg' hq _ h (by omega)
      (fun t h1 h2 => Finset.mem_image_of_mem q (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  · exact (reach_seg' hq _ h (by omega)
      (fun t h1 h2 => Finset.mem_image_of_mem q (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))).symm
theorem cpl_iff [DecidableEq V] {G : SimpleGraph V} {q : ℕ → V} {a b : ℕ} {v : V} :
    IsCompleteTo G v (((Finset.Icc a b).image q : Finset V) : Set V) ↔
      ∀ t, a ≤ t → t ≤ b → G.Adj v (q t) := by
  unfold IsCompleteTo
  constructor
  · intro h t h1 h2
    exact h _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_Icc.mpr ⟨h1, h2⟩)))
  · intro h x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [Finset.mem_Icc] at ht
    exact h t ht.1 ht.2
theorem notin_img [DecidableEq V] {q : ℕ → V} {a b : ℕ} {v : V}
    (h : ∀ t, a ≤ t → t ≤ b → q t ≠ v) : v ∉ (((Finset.Icc a b).image q : Finset V) : Set V) := by
  intro hv
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  rw [Finset.mem_Icc] at ht
  exact h t ht.1 ht.2 he
theorem w155 [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : F6 G) {c : ℕ → V} {m : ℕ}
    (hc : IHole G c m) (X : Set V) (hX : IsConnectedSet Gᶜ X) (hCX : ∀ i, i < m → c i ∉ X)
    {a k : ℕ} (ha : a < m) (hk2 : 2 ≤ k) (hkm : k + 2 ≤ m) (h0 : IsCompleteTo G (c a) X)
    (hk : IsCompleteTo G (c ((a + k) % m)) X)
    (hint : ∀ t, 0 < t → t < k → ¬ IsCompleteTo G (c ((a + t) % m)) X) : Even k := by
  have hm : 0 < m := by omega
  refine SPGT.S15.crst_15_5 G hG ((List.range m).map c) (isHole_of_IHole hc) X hX
    (fun v hv => by obtain ⟨i, hi, rfl⟩ := mem_range_map.mp hv; exact hCX i hi) a k
    (by simpa using ha) hk2 (by simpa using hkm) ?_ ?_
  · intro v hv
    rw [cyc_range_map _ _ _ _ hm, cyc_range_map _ _ _ _ hm] at hv
    rcases hv with hv | hv <;> obtain rfl := Option.some.inj hv
    · rwa [Nat.add_zero, Nat.mod_eq_of_lt ha]
    · exact hk
  · intro t v h1 h2 hv
    rw [cyc_range_map _ _ _ _ hm] at hv
    obtain rfl := Option.some.inj hv
    exact hint t h1 h2
theorem w154 [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : F6 G) {p : ℕ → V} {L : ℕ}
    (hp : IP G p L) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s + 2 ≤ L) {q : ℕ → V} {n : ℕ}
    (hq : IP Gᶜ q (n + 1)) (hq0 : q 0 = p s) (hq1 : q (n + 1) = p (s + 1)) (hn : 2 ≤ n)
    (hodd : Odd n) (hends : ∀ t, 1 ≤ t → t ≤ n → G.Adj (p 0) (q t) ∧ G.Adj (p L) (q t)) :
    False := by
  let Q : List V := (List.range n).map (fun t => q (t + 1))
  have hlist : (List.range (n + 1 + 1)).map q = p s :: (Q ++ [p (s + 1)]) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, Function.comp_def, hq0, Q]
    rw [← hq1]
  have hQ : IsInducedPath Gᶜ (p s :: (Q ++ [p (s + 1)])) := hlist ▸ isInducedPath_of_IP hq
  have hQlen : Q.length = n := by simp [Q]
  have hPlen : ((List.range (L + 1)).map p).length = L + 1 := by simp
  have := SPGT.S15.crst_15_4 G hG ((List.range (L + 1)).map p) (isInducedPath_of_IP hp) s hs1
    (by rw [hPlen]; omega) (p s) (p (s + 1)) (get_rm.mpr ⟨by omega, rfl⟩)
    (get_rm.mpr ⟨by omega, rfl⟩) Q hQ (by rw [hQlen]; exact hn) ?_
  · rw [hQlen] at this
    exact (Nat.not_even_iff_odd.mpr hodd) this.1
  · intro x hx v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at ht
    rw [head_L, last_L] at hv
    rcases hv with hv | hv <;> obtain rfl := Option.some.inj hv
    · exact (hends (t + 1) (by omega) (by omega)).1
    · exact (hends (t + 1) (by omega) (by omega)).2
theorem gadj_iff {G : SimpleGraph V} {u v : V} (huv : u ≠ v) : Gᶜ.Adj u v ↔ ¬ G.Adj u v := by
  simp [SimpleGraph.compl_adj, huv]
theorem apexC {G : SimpleGraph V} (hB : IsBerge G) {r : ℕ → V} {L : ℕ} (hr : IP Gᶜ r L)
    (hL : 2 ≤ L) (hodd : Odd L) (z : V) (hz : ∀ t, t ≤ L → z ≠ r t) (h0 : ¬ G.Adj z (r 0))
    (hL' : ¬ G.Adj z (r L)) (hm : ∀ t, 0 < t → t < L → G.Adj z (r t)) : False := by
  have := apex_even hB.2 hr hL z hz ((gadj_iff (hz 0 (by omega))).mpr h0)
    ((gadj_iff (hz L le_rfl)).mpr hL')
    (fun t h1 h2 h => ((gadj_iff (hz t (by omega))).mp h) (hm t h1 h2))
  exact (Nat.not_even_iff_odd.mpr hodd) this
theorem closeC {G : SimpleGraph V} (hB : IsBerge G) {r : ℕ → V} {L : ℕ} (hr : IP Gᶜ r L)
    (hL : 1 ≤ L) {x y : V} (hxy0 : x ≠ y) (hxy : ¬ G.Adj x y) (hdx : ∀ t, t ≤ L → r t ≠ x)
    (hdy : ∀ t, t ≤ L → r t ≠ y) (h0y : ¬ G.Adj (r 0) y) (hLx : ¬ G.Adj (r L) x)
    (hmx : ∀ t, t < L → G.Adj (r t) x) (hmy : ∀ t, 0 < t → t ≤ L → G.Adj (r t) y) :
    Even (L + 3) :=
  close_even hB.2 hr hL ((gadj_iff hxy0).mpr hxy) hdx hdy ((gadj_iff (hdy 0 (by omega))).mpr h0y)
    ((gadj_iff (hdx L le_rfl)).mpr hLx)
    (fun t ht h => ((gadj_iff (hdx t (by omega))).mp h) (hmx t ht))
    (fun t h1 h2 h => ((gadj_iff (hdy t h2)).mp h) (hmy t h1 h2))
def Y1 (G : SimpleGraph V) (c q : ℕ → V) (n i : ℕ) : Prop := ∀ t, 1 ≤ t → t ≤ n - 1 → G.Adj (c i) (q t)
def Y2 (G : SimpleGraph V) (c q : ℕ → V) (n i : ℕ) : Prop := ∀ t, 2 ≤ t → t ≤ n → G.Adj (c i) (q t)
structure Cfg (G : SimpleGraph V) (c : ℕ → V) (m : ℕ) (q : ℕ → V) (n : ℕ) : Prop where
  hole : IHole G c m
  m6 : 6 ≤ m
  anti : IP Gᶜ q (n + 1)
  q0 : q 0 = c 0
  q1 : q (n + 1) = c 1
  nodd : Odd n
  n3 : 3 ≤ n
section cfg
variable {G : SimpleGraph V} {c : ℕ → V} {m : ℕ} {q : ℕ → V} {n : ℕ}
theorem Cfg.hadj (K : Cfg G c m q n) {i j : ℕ} (hi : i < m) (hj : j < m) :
    G.Adj (c i) (c j) ↔ SPGT.S17.cadj m i j := K.hole.adj' hi hj
theorem Cfg.qadj (K : Cfg G c m q n) {t t' : ℕ} (ht : t ≤ n + 1) (ht' : t' ≤ n + 1) :
    G.Adj (q t) (q t') ↔ (t ≠ t' ∧ ¬ (t + 1 = t' ∨ t' + 1 = t)) := by
  by_cases he : t = t'
  · subst he; simp
  · have hne : q t ≠ q t' := fun h => he (K.anti.inj _ _ ht ht' h)
    rw [← not_iff_not, ← gadj_iff hne, K.anti.adj _ _ ht ht']
    tauto
theorem Cfg.cinj (K : Cfg G c m q n) {i j : ℕ} (hi : i < m) (hj : j < m) (h : c i = c j) : i = j :=
  K.hole.inj _ _ hi hj h
theorem Cfg.both (K : Cfg G c m q n) {i : ℕ} (h1 : Y1 G c q n i) (h2 : Y2 G c q n i) :
    ∀ t, 1 ≤ t → t ≤ n → G.Adj (c i) (q t) := by
  have := K.n3
  intro t ht1 ht2
  rcases Nat.lt_or_ge t 2 with h | h
  · exact h1 t ht1 (by omega)
  · exact h2 t h ht2
theorem Cfg.c0q (K : Cfg G c m q n) {t : ℕ} (h2 : 2 ≤ t) (hn : t ≤ n + 1) : G.Adj (c 0) (q t) := by
  rw [← K.q0, K.qadj (by omega) hn]; omega
theorem Cfg.c0q1 (K : Cfg G c m q n) : ¬ G.Adj (c 0) (q 1) := by
  have := K.n3
  rw [← K.q0, K.qadj (by omega) (by omega)]; omega
theorem Cfg.c1q (K : Cfg G c m q n) {t : ℕ} (ht : t + 1 ≤ n) : G.Adj (c 1) (q t) := by
  rw [← K.q1, K.qadj (by omega) (by omega)]; omega
theorem Cfg.c1qn (K : Cfg G c m q n) : ¬ G.Adj (c 1) (q n) := by
  rw [← K.q1, K.qadj (by omega) (by omega)]; omega
theorem Cfg.not1 (K : Cfg G c m q n) : ¬ Y2 G c q n 1 := fun h => K.c1qn (h n (by have := K.n3; omega) le_rfl)
theorem Cfg.Y1_0 (K : Cfg G c m q n) : ¬ Y1 G c q n 0 :=
  fun h => K.c0q1 (h 1 le_rfl (by have := K.n3; omega))
theorem Cfg.Y2_0 (K : Cfg G c m q n) : Y2 G c q n 0 := fun t h1 h2 => K.c0q h1 (by omega)
theorem Cfg.Y1_1 (K : Cfg G c m q n) : Y1 G c q n 1 := fun t h1 h2 => K.c1q (by have := K.n3; omega)
theorem miss1 {i : ℕ} (hn : 3 ≤ n) (h2 : Y2 G c q n i) (h1 : ¬ Y1 G c q n i) : ¬ G.Adj (c i) (q 1) := by
  intro h
  apply h1
  intro t ht1 ht2
  rcases Nat.lt_or_ge t 2 with h' | h'
  · rw [show t = 1 by omega]; exact h
  · exact h2 t h' (by omega)
theorem missn {i : ℕ} (hn : 3 ≤ n) (h1 : Y1 G c q n i) (h2 : ¬ Y2 G c q n i) : ¬ G.Adj (c i) (q n) := by
  intro h
  apply h2
  intro t ht1 ht2
  rcases Nat.lt_or_ge t n with h' | h'
  · exact h1 t (by omega) (by omega)
  · rw [show t = n by omega]; exact h
def crefl (c : ℕ → V) (m : ℕ) : ℕ → V := fun t => c (refI m 1 t)
def qrefl (q : ℕ → V) (n : ℕ) : ℕ → V := fun t => q (n + 1 - t)
theorem refI1 {m i : ℕ} (h : 2 ≤ i) : refI m 1 i = m + 1 - i := by
  unfold refI; split_ifs <;> omega
theorem Cfg.refl (K : Cfg G c m q n) : Cfg G (crefl c m) m (qrefl q n) n where
  hole := by
    have := K.m6
    exact K.hole.comp _ (fun t ht => by unfold refI; split_ifs <;> omega)
      (fun s t hs ht hst => by unfold refI at hst; split_ifs at hst <;> omega)
      (fun s t hs ht => by unfold refI cadj; split_ifs <;> omega)
  m6 := K.m6
  anti := K.anti.rev
  q0 := by simp [qrefl, crefl, refI, K.q1]
  q1 := by simp [qrefl, crefl, refI, K.q0]
  nodd := K.nodd
  n3 := K.n3
theorem crefl_eq {i : ℕ} (h : 2 ≤ i) : crefl c m i = c (m + 1 - i) := by
  simp only [crefl, refI1 h]
theorem Y1_refl (K : Cfg G c m q n) {i : ℕ} (hi2 : 2 ≤ i) :
    Y1 G (crefl c m) (qrefl q n) n i ↔ Y2 G c q n (m + 1 - i) := by
  have := K.n3
  unfold Y1 Y2
  rw [crefl_eq hi2]
  constructor
  · intro h t h1 h2
    have := h (n + 1 - t) (by omega) (by omega)
    simp only [qrefl] at this
    rwa [show n + 1 - (n + 1 - t) = t by omega] at this
  · intro h t h1 h2
    simp only [qrefl]
    exact h _ (by omega) (by omega)
theorem Y2_refl (K : Cfg G c m q n) {i : ℕ} (hi2 : 2 ≤ i) :
    Y2 G (crefl c m) (qrefl q n) n i ↔ Y1 G c q n (m + 1 - i) := by
  have := K.n3
  unfold Y1 Y2
  rw [crefl_eq hi2]
  constructor
  · intro h t h1 h2
    have := h (n + 1 - t) (by omega) (by omega)
    simp only [qrefl] at this
    rwa [show n + 1 - (n + 1 - t) = t by omega] at this
  · intro h t h1 h2
    simp only [qrefl]
    exact h _ (by omega) (by omega)
theorem disj_refl (K : Cfg G c m q n) (hdisj : ∀ t, 1 ≤ t → t ≤ n → ∀ i, i < m → q t ≠ c i) :
    ∀ t, 1 ≤ t → t ≤ n → ∀ i, i < m → qrefl q n t ≠ crefl c m i := by
  intro t h1 h2 i hi
  have := K.m6
  simp only [qrefl, crefl]
  exact hdisj _ (by omega) (by omega) _ (by unfold refI; split_ifs <;> omega)
theorem claim1a (hB : IsBerge G) (K : Cfg G c m q n)
    (hdisj : ∀ t, 1 ≤ t → t ≤ n → ∀ i, i < m → q t ≠ c i)
    {i : ℕ} (hi2 : 2 ≤ i) (him : i < m) (h1 : Y1 G c q n i) (h2 : ¬ Y2 G c q n i) : i = m - 1 := by
  by_contra hne
  have hn := K.n3
  refine apexC hB (K.anti.mono_len (by omega : n ≤ n + 1)) (by omega) K.nodd (c i)
    (fun t ht => ?_) ?_ (missn hn h1 h2) (fun t h1' h2' => h1 t h1' (by omega))
  · rcases Nat.eq_zero_or_pos t with rfl | ht0
    · rw [K.q0]; intro h; have := K.cinj him (by omega) h; omega
    · exact (hdisj t ht0 ht i him).symm
  · rw [K.q0, K.hadj him (by omega)]; unfold cadj; omega
theorem claim1b (hB : IsBerge G) (K : Cfg G c m q n)
    (hdisj : ∀ t, 1 ≤ t → t ≤ n → ∀ i, i < m → q t ≠ c i)
    {i : ℕ} (hi2 : 2 ≤ i) (him : i < m) (h2 : Y2 G c q n i) (h1 : ¬ Y1 G c q n i) : i = 2 := by
  have := K.m6
  have e : m + 1 - (m + 1 - i) = i := by omega
  have := claim1a hB K.refl (disj_refl K hdisj) (i := m + 1 - i) (by omega) (by omega)
    ((Y1_refl K (by omega)).mpr (by rwa [e])) (by rw [Y2_refl K (by omega), e]; exact h1)
  omega
theorem cross (hB : IsBerge G) (K : Cfg G c m q n)
    (hdisj : ∀ t, 1 ≤ t → t ≤ n → ∀ i, i < m → q t ≠ c i)
    (a2 : Y2 G c q n 2) (a1 : ¬ Y1 G c q n 2) (b1 : Y1 G c q n (m - 1)) (b2 : ¬ Y2 G c q n (m - 1)) :
    False := by
  have hn := K.n3
  have hm := K.m6
  have hr : IP Gᶜ (fun t => q (1 + t)) (n - 1) := by
    have := K.anti.sub 1 n (by omega) (by omega)
    exact this
  have := closeC hB hr (by omega) (x := c (m - 1)) (y := c 2)
    (fun h => by have := K.cinj (by omega) (by omega) h; omega)
    (by rw [K.hadj (by omega) (by omega)]; unfold cadj; omega)
    (fun t ht => hdisj _ (by omega) (by omega) _ (by omega))
    (fun t ht => hdisj _ (by omega) (by omega) _ (by omega))
    (fun h => miss1 hn a2 a1 (by simpa [G.adj_comm] using h))
    (fun h => missn hn b1 b2 (by rw [show 1 + (n - 1) = n by omega] at h; exact h.symm))
    (fun t ht => (b1 (1 + t) (by omega) (by omega)).symm)
    (fun t h1 h2 => (a2 (1 + t) (by omega) (by omega)).symm)
  rw [Nat.even_iff] at this
  have := K.nodd
  rw [Nat.odd_iff] at this
  omega
end cfg
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
section cfg2
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {c : ℕ → V} {m : ℕ} {q : ℕ → V} {n : ℕ}
abbrev XA (q : ℕ → V) (n : ℕ) : Set V := (((Finset.Icc 1 (n - 1)).image q : Finset V) : Set V)
abbrev XB (q : ℕ → V) (n : ℕ) : Set V := (((Finset.Icc 2 n).image q : Finset V) : Set V)
theorem modv {a t m : ℕ} (h : a + t < m) : (a + t) % m = a + t := Nat.mod_eq_of_lt h
theorem claim2a (hG : F6 G) (K : Cfg G c m q n)
    (hdisj : ∀ t, 1 ≤ t → t ≤ n → ∀ i, i < m → q t ≠ c i)
    (hex : ∃ i, 2 ≤ i ∧ i ≤ m - 2 ∧ Y1 G c q n i) : Y1 G c q n 2 ∧ Y2 G c q n 2 := by
  have hB : IsBerge G := hG.1.1.1
  have hn := K.n3
  have hm := K.m6
  have hmev : Even m := K.hole.even hB.1
  rw [Nat.even_iff] at hmev
  have hconA : IsConnectedSet Gᶜ (XA q n) := segConn K.anti 1 (n - 1) (by omega)
  have hconB : IsConnectedSet Gᶜ (XB q n) := segConn K.anti 2 n (by omega)
  have hdA : ∀ i, i < m → c i ∉ XA q n :=
    fun i hi => notin_img (fun t h1 h2 => hdisj t h1 (by omega) i hi)
  have hdB : ∀ i, i < m → c i ∉ XB q n :=
    fun i hi => notin_img (fun t h1 h2 => hdisj t (by omega) h2 i hi)
  have cA : ∀ i, IsCompleteTo G (c i) (XA q n) ↔ Y1 G c q n i := fun i => cpl_iff
  have cB : ∀ i, IsCompleteTo G (c i) (XB q n) ↔ Y2 G c q n i := fun i => cpl_iff
  obtain ⟨i, hi2, him, hYi, hmin⟩ := exists_min hex
  have hY2i : Y2 G c q n i := by
    by_contra h
    have := claim1a hB K hdisj hi2 (by omega) hYi h
    omega
  rcases Nat.eq_or_lt_of_le hi2 with rfl | hi3
  · exact ⟨hYi, hY2i⟩
  exfalso
  have eA : Even (i - 1) := by
    refine w155 hG K.hole _ hconA hdA (a := 1) (k := i - 1) (by omega) (by omega) (by omega)
      ((cA 1).mpr K.Y1_1) ?_ ?_
    · rw [show 1 + (i - 1) = i by omega, Nat.mod_eq_of_lt (by omega)]; exact (cA i).mpr hYi
    · intro t h1 h2
      rw [modv (by omega), cA]
      exact hmin (1 + t) (by omega) (by omega)
  have hY22 : Y2 G c q n 2 := by
    have : ∃ h, 2 ≤ h ∧ h < i ∧ Y2 G c q n h := by
      by_contra hno
      push Not at hno
      have := w155 hG K.hole _ hconB hdB (a := 0) (k := i) (by omega) (by omega) (by omega)
        ((cB 0).mpr K.Y2_0) (by rw [modv (by omega), cB]; simpa using hY2i) (by
          intro t h1 h2
          rw [modv (by omega), cB, Nat.zero_add]
          rcases Nat.lt_or_ge t 2 with h | h
          · rw [show t = 1 by omega]; exact K.not1
          · exact hno t h h2)
      rw [Nat.even_iff] at this eA
      omega
    obtain ⟨h, h2, hi, hY⟩ := this
    have := claim1b hB K hdisj h2 (by omega) hY (hmin h h2 hi)
    subst this
    exact hY
  have hN12 : ¬ Y1 G c q n 2 := hmin 2 le_rfl hi3
  have hi3' : i = 3 := by
    by_contra hne
    have := w155 hG K.hole _ hconB hdB (a := 2) (k := i - 2) (by omega) (by omega) (by omega)
      ((cB 2).mpr hY22) (by rw [show 2 + (i - 2) = i by omega, Nat.mod_eq_of_lt (by omega), cB]; exact hY2i) (by
        intro t h1 h2
        rw [modv (by omega), cB]
        intro hY
        by_cases hY1 : Y1 G c q n (2 + t)
        · exact hmin (2 + t) (by omega) (by omega) hY1
        · have := claim1b hB K hdisj (by omega) (by omega) hY hY1
          omega)
    rw [Nat.even_iff] at this eA
    omega
  subst hi3'
  obtain ⟨j, hj3, hjm, hY2j, hmax⟩ := exists_max (P := fun j => Y2 G c q n j) (i := 3) (j := m - 1)
    ⟨3, le_rfl, by omega, hY2i⟩
  have hY1j : Y1 G c q n j := by
    by_contra h
    have := claim1b hB K hdisj (by omega) (by omega) hY2j h
    omega
  have hj4 : j ≤ 4 := by
    by_contra hj5
    refine w154 hG (holeSeg K.hole (a := j) (L := m - j + 3) (by omega) (by omega)) (s := m - j)
      (by omega) (by omega) K.anti ?_ ?_ (by omega) K.nodd ?_
    · rw [show j + (m - j) = m by omega, Nat.mod_self]; exact K.q0
    · rw [show j + (m - j + 1) = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact K.q1
    · intro t h1 h2
      rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), show j + (m - j + 3) = 3 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact ⟨K.both hY1j hY2j t h1 h2, K.both hYi hY2i t h1 h2⟩
  have hj4' : j = 4 := by
    have := w155 hG K.hole _ hconB hdB (a := j) (k := m - j) (by omega) (by omega) (by omega)
      ((cB j).mpr hY2j) (by rw [show j + (m - j) = m by omega, Nat.mod_self, cB]; exact K.Y2_0) (by
        intro t h1 h2
        rw [modv (by omega), cB]
        exact hmax (j + t) (by omega) (by omega))
    rw [Nat.even_iff] at this
    omega
  subst hj4'
  obtain ⟨k, hk5, hkm, hY1k⟩ : ∃ k, 5 ≤ k ∧ k ≤ m - 1 ∧ Y1 G c q n k := by
    by_contra hno
    push Not at hno
    have := w155 hG K.hole _ hconA hdA (a := 4) (k := m - 3) (by omega) (by omega) (by omega)
      ((cA 4).mpr hY1j) (by
        rw [show 4 + (m - 3) = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), cA]
        exact K.Y1_1) (by
        intro t h1 h2
        rw [cA]
        by_cases ht : 4 + t < m
        · rw [modv ht]; exact hno _ (by omega) (by omega)
        · rw [show 4 + t = 0 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          exact K.Y1_0)
    rw [Nat.even_iff] at this
    omega
  have hN2k : ¬ Y2 G c q n k := hmax k (by omega) (by omega)
  have := claim1a hB K hdisj (by omega) (by omega) hY1k hN2k
  subst this
  exact cross hB K hdisj hY22 hN12 hY1k hN2k
def inS (G : SimpleGraph V) (c q : ℕ → V) (n i : ℕ) : Prop := Y1 G c q n i ∨ Y2 G c q n i
theorem final (hG : F6 G) (K : Cfg G c m q n)
    (hdisj : ∀ t, 1 ≤ t → t ≤ n → ∀ i, i < m → q t ≠ c i) (hno : ¬ (Y1 G c q n 2 ∧ Y2 G c q n 2)) :
    ∀ i j, 2 ≤ i → i < m → 2 ≤ j → j < m → inS G c q n i → inS G c q n j →
      i = j ∧ (i = 2 ∨ i = m - 1) := by
  have hB : IsBerge G := hG.1.1.1
  have hn := K.n3
  have hm := K.m6
  have hmev : Even m := K.hole.even hB.1
  rw [Nat.even_iff] at hmev
  have hY1 : ∀ i, 2 ≤ i → i < m → Y1 G c q n i → i = m - 1 := by
    intro i h2 hm' hY
    by_contra hne
    exact hno (claim2a hG K hdisj ⟨i, h2, by omega, hY⟩)
  have loc : ∀ i, 2 ≤ i → i < m → inS G c q n i → i = 2 ∨ i = m - 1 := by
    intro i h2 hm' hS
    rcases hS with h | h
    · exact Or.inr (hY1 i h2 hm' h)
    · by_cases h1 : Y1 G c q n i
      · exact Or.inr (hY1 i h2 hm' h1)
      · exact Or.inl (claim1b hB K hdisj h2 hm' h h1)
  have two : ¬ (inS G c q n 2 ∧ inS G c q n (m - 1)) := by
    rintro ⟨h2, hm1⟩
    have hN1 : ¬ Y1 G c q n 2 := fun h => by have := hY1 2 le_rfl (by omega) h; omega
    have hY22 : Y2 G c q n 2 := h2.resolve_left hN1
    have hN2 : ¬ Y2 G c q n (m - 1) := by
      intro hY
      have := w155 hG K.hole _ (segConn K.anti 2 n (by omega))
        (fun i hi => notin_img (fun t h1 h2 => hdisj t (by omega) h2 i hi)) (a := 2) (k := m - 3)
        (by omega) (by omega) (by omega) (cpl_iff.mpr hY22)
        (by rw [show 2 + (m - 3) = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]; exact cpl_iff.mpr hY) (by
          intro t h1 h2 hc
          rw [modv (by omega)] at hc
          have := loc (2 + t) (by omega) (by omega) (Or.inr (cpl_iff.mp hc))
          omega)
      rw [Nat.even_iff] at this
      omega
    exact cross hB K hdisj hY22 hN1 (hm1.resolve_right hN2) hN2
  intro i j hi2 him hj2 hjm hSi hSj
  have li := loc i hi2 him hSi
  have lj := loc j hj2 hjm hSj
  refine ⟨?_, li⟩
  rcases li with rfl | rfl <;> rcases lj with rfl | rfl
  · rfl
  · exact absurd ⟨hSi, hSj⟩ two
  · exact absurd ⟨hSj, hSi⟩ two
  · rfl
theorem inS_refl (K : Cfg G c m q n) {i : ℕ} (hi2 : 2 ≤ i) :
    inS G (crefl c m) (qrefl q n) n i ↔ inS G c q n (m + 1 - i) := by
  unfold inS
  rw [Y1_refl K hi2, Y2_refl K hi2]
  exact Or.comm
theorem coreB (hG : F6 G) (K : Cfg G c m q n)
    (hdisj : ∀ t, 1 ≤ t → t ≤ n → ∀ i, i < m → q t ≠ c i) :
    ∀ i j, 2 ≤ i → i < m → 2 ≤ j → j < m → inS G c q n i → inS G c q n j →
      i = j ∧ (i = 2 ∨ i = m - 1) := by
  have hB : IsBerge G := hG.1.1.1
  have hn := K.n3
  have hm := K.m6
  by_cases h : Y1 G c q n 2 ∧ Y2 G c q n 2
  · have hno : ¬ (Y1 G c q n (m - 1) ∧ Y2 G c q n (m - 1)) := by
      rintro ⟨a1, a2⟩
      have := closeC hB K.anti (by omega) (x := c (m - 1)) (y := c 2)
        (fun h => by have := K.cinj (by omega) (by omega) h; omega)
        (by rw [K.hadj (by omega) (by omega)]; unfold cadj; omega)
        (fun t ht => by
          rcases Nat.eq_zero_or_pos t with rfl | h0
          · rw [K.q0]; intro h; have := K.cinj (by omega) (by omega) h; omega
          · rcases Nat.lt_or_ge t (n + 1) with h1 | h1
            · exact hdisj t h0 (by omega) _ (by omega)
            · rw [show t = n + 1 by omega, K.q1]; intro h; have := K.cinj (by omega) (by omega) h; omega)
        (fun t ht => by
          rcases Nat.eq_zero_or_pos t with rfl | h0
          · rw [K.q0]; intro h; have := K.cinj (by omega) (by omega) h; omega
          · rcases Nat.lt_or_ge t (n + 1) with h1 | h1
            · exact hdisj t h0 (by omega) _ (by omega)
            · rw [show t = n + 1 by omega, K.q1]; intro h; have := K.cinj (by omega) (by omega) h; omega)
        (by rw [K.q0, K.hadj (by omega) (by omega)]; unfold cadj; omega)
        (by rw [K.q1, K.hadj (by omega) (by omega)]; unfold cadj; omega)
        (fun t ht => by
          rcases Nat.eq_zero_or_pos t with rfl | h0
          · rw [K.q0, K.hadj (by omega) (by omega)]; unfold cadj; omega
          · exact (K.both a1 a2 t h0 (by omega)).symm)
        (fun t h0 ht => by
          rcases Nat.lt_or_ge t (n + 1) with h1 | h1
          · exact (K.both h.1 h.2 t h0 (by omega)).symm
          · rw [show t = n + 1 by omega, K.q1, K.hadj (by omega) (by omega)]; unfold cadj; omega)
      rw [Nat.even_iff] at this
      have := K.nodd
      rw [Nat.odd_iff] at this
      omega
    have hno' : ¬ (Y1 G (crefl c m) (qrefl q n) n 2 ∧ Y2 G (crefl c m) (qrefl q n) n 2) := by
      rw [Y1_refl K le_rfl, Y2_refl K le_rfl, show m + 1 - 2 = m - 1 by omega]
      exact fun h' => hno ⟨h'.2, h'.1⟩
    intro i j hi2 him hj2 hjm hSi hSj
    have := final hG K.refl (disj_refl K hdisj) hno' (m + 1 - i) (m + 1 - j) (by omega) (by omega)
      (by omega) (by omega) ((inS_refl K (by omega)).mpr (by rwa [show m + 1 - (m + 1 - i) = i by omega]))
      ((inS_refl K (by omega)).mpr (by rwa [show m + 1 - (m + 1 - j) = j by omega]))
    omega
  · exact final hG K hdisj h
theorem onC (K : Cfg G c m q n) {t i : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ n) (hi : i < m) (he : q t = c i) :
    (i = m - 1 ∧ t = n) ∨ (i = 2 ∧ t = 1) := by
  have hn := K.n3
  have hm := K.m6
  have hi0 : i ≠ 0 := by
    rintro rfl; rw [← K.q0] at he; have := K.anti.inj _ _ (by omega) (by omega) he; omega
  have hi1 : i ≠ 1 := by
    rintro rfl; rw [← K.q1] at he; have := K.anti.inj _ _ (by omega) (by omega) he; omega
  by_cases ht : t = 1
  · subst ht
    have : G.Adj (q 1) (q (n + 1)) := by rw [K.qadj (by omega) (by omega)]; omega
    rw [he, K.q1, K.hadj hi (by omega)] at this
    unfold cadj at this
    right; omega
  · have : G.Adj (q t) (q 0) := by rw [K.qadj (by omega) (by omega)]; omega
    rw [he, K.q0, K.hadj hi (by omega)] at this
    unfold cadj at this
    have hi' : i = m - 1 := by omega
    left
    refine ⟨hi', ?_⟩
    have h' : ¬ G.Adj (q t) (q (n + 1)) := by
      rw [he, K.q1, K.hadj hi (by omega)]; unfold cadj; omega
    rw [K.qadj (by omega) (by omega)] at h'
    omega
theorem caseA (hG : F6 G) (K : Cfg G c m q n) (hA : ∃ t, 1 ≤ t ∧ t ≤ n ∧ q t = c (m - 1)) :
    ∀ i, 2 ≤ i → i < m → ¬ inS G c q n i := by
  have hB : IsBerge G := hG.1.1.1
  have hn := K.n3
  have hm := K.m6
  obtain ⟨t, ht1, htn, ht⟩ := hA
  have htn' : t = n := by
    rcases onC K ht1 htn (by omega) ht with h | h
    · exact h.2
    · omega
  subst htn'
  have hoff : ∀ s, 1 ≤ s → s ≤ t - 1 → ∀ i, i < m → q s ≠ c i := by
    intro s h1 h2 i hi he
    rcases onC K h1 (by omega) hi he with h | h
    · omega
    · obtain ⟨rfl, rfl⟩ := h
      have : G.Adj (q 1) (q t) := by rw [K.qadj (by omega) (by omega)]; omega
      rw [he, ht, K.hadj (by omega) (by omega)] at this
      unfold cadj at this
      omega
  intro i hi2 him hS
  by_cases hi : i = m - 1
  · subst hi
    rcases hS with h | h
    · have := h (t - 1) (by omega) le_rfl
      rw [← ht, K.qadj (by omega) (by omega)] at this
      omega
    · have := h t (by omega) le_rfl
      rw [← ht] at this
      exact G.loopless.irrefl _ this
  by_cases hi' : i = m - 2
  · subst hi'
    rcases hS with h | h
    · have := w155 hG K.hole _ (segConn K.anti 1 (t - 1) (by omega))
        (fun i hi => notin_img (fun s h1 h2 => hoff s h1 h2 i hi)) (a := m - 2) (k := 3)
        (by omega) (by omega) (by omega) (cpl_iff.mpr h)
        (by rw [show m - 2 + 3 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            exact cpl_iff.mpr K.Y1_1) (by
          intro s h1 h2 hc
          rw [cpl_iff] at hc
          rcases Nat.lt_or_ge s 2 with hs | hs
          · rw [show m - 2 + s = m - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hc
            have := hc (t - 1) (by omega) le_rfl
            rw [← ht, K.qadj (by omega) (by omega)] at this
            omega
          · rw [show m - 2 + s = 0 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hc
            exact K.Y1_0 hc)
      rw [Nat.even_iff] at this
      omega
    · have hN1 : ¬ Y1 G c q t (m - 2) := by
        intro h1
        have := w155 hG K.hole _ (segConn K.anti 1 (t - 1) (by omega))
          (fun i hi => notin_img (fun s h1 h2 => hoff s h1 h2 i hi)) (a := m - 2) (k := 3)
          (by omega) (by omega) (by omega) (cpl_iff.mpr h1)
          (by rw [show m - 2 + 3 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              exact cpl_iff.mpr K.Y1_1) (by
            intro s h1 h2 hc
            rw [cpl_iff] at hc
            rcases Nat.lt_or_ge s 2 with hs | hs
            · rw [show m - 2 + s = m - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hc
              have := hc (t - 1) (by omega) le_rfl
              rw [← ht, K.qadj (by omega) (by omega)] at this
              omega
            · rw [show m - 2 + s = 0 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hc
              exact K.Y1_0 hc)
        rw [Nat.even_iff] at this
        omega
      have hr : IP Gᶜ (fun s => q (1 + s)) t := by
        have := K.anti.sub 1 (t + 1) (by omega) le_rfl
        simpa using this
      refine apexC hB hr (by omega) K.nodd (c (m - 2)) (fun s hs => ?_) (miss1 hn h hN1) ?_ ?_
      · rcases Nat.eq_zero_or_pos s with rfl | h0
        · exact fun he => hoff 1 le_rfl (by omega) (m - 2) (by omega) he.symm
        · rcases Nat.lt_or_ge s t with h1 | h1
          · intro he
            have := h (1 + s) (by omega) (by omega)
            rw [← he] at this
            exact G.loopless.irrefl _ this
          · rw [show 1 + s = t + 1 by omega, K.q1]
            intro he; have := K.cinj (by omega) (by omega) he; omega
      · rw [show 1 + t = t + 1 by omega, K.q1, K.hadj (by omega) (by omega)]; unfold cadj; omega
      · intro s h1 h2; exact h (1 + s) (by omega) (by omega)
  have hN2 : ¬ Y2 G c q t i := by
    intro h
    have := h t (by omega) le_rfl
    rw [ht, K.hadj (by omega) (by omega)] at this
    unfold cadj at this
    omega
  have h1 : Y1 G c q t i := hS.resolve_right hN2
  refine apexC hB (K.anti.mono_len (by omega : t ≤ t + 1)) (by omega) K.nodd (c i)
    (fun s hs => ?_) ?_ ?_ (fun s h1' h2' => h1 s h1' (by omega))
  · rcases Nat.eq_zero_or_pos s with rfl | h0
    · rw [K.q0]; intro he; have := K.cinj (by omega) (by omega) he; omega
    · rcases Nat.lt_or_ge s t with h1' | h1'
      · intro he
        have := h1 s h0 (by omega)
        rw [← he] at this
        exact G.loopless.irrefl _ this
      · rw [show s = t by omega, ht]; intro he; have := K.cinj (by omega) (by omega) he; omega
  · rw [K.q0, K.hadj (by omega) (by omega)]; unfold cadj; omega
  · rw [ht, K.hadj (by omega) (by omega)]; unfold cadj; omega
theorem crefl_m1 (hm : 3 ≤ m) : crefl c m (m - 1) = c 2 := by
  rw [crefl_eq (by omega), show m + 1 - (m - 1) = 2 by omega]
theorem core156 (hG : F6 G) (K : Cfg G c m q n) :
    ∀ i j, 2 ≤ i → i < m → 2 ≤ j → j < m → inS G c q n i → inS G c q n j →
      i = j ∧ (i = 2 ∨ i = m - 1) := by
  have hn := K.n3
  have hm := K.m6
  by_cases hA : ∃ t, 1 ≤ t ∧ t ≤ n ∧ ∃ i, i < m ∧ q t = c i
  · obtain ⟨t, h1, h2, i, hi, he⟩ := hA
    rcases onC K h1 h2 hi he with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · intro a b ha _ _ _ hSa
      exact absurd hSa (caseA hG K ⟨t, h1, h2, he⟩ a ha (by omega))
    · intro a b ha ham _ _ hSa
      exfalso
      refine caseA hG K.refl ⟨n, le_trans (by omega) hn, le_rfl, ?_⟩ (m + 1 - a) (by omega) (by omega)
        ((inS_refl K (by omega)).mpr (by rwa [show m + 1 - (m + 1 - a) = a by omega]))
      rw [crefl_m1 (by omega)]
      simp only [qrefl, show n + 1 - n = 1 by omega]
      exact he
  · push Not at hA
    exact coreB hG K (fun t h1 h2 i hi => hA t h1 h2 i hi)
end cfg2
end SPGT.S17
set_option autoImplicit false
open StrongPerfectGraph.Main SPGT SPGT.RR SPGT.S17
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : SPGT.F6 G)
    (C : List V) (hC : IsHole G C) (h6 : 6 ≤ C.length) (p1 p2 : V) (hp1 : C[0]? = some p1)
    (hp2 : C[1]? = some p2) (Q : List V) (hQ : IsInducedPath Gᶜ (p1 :: (Q ++ [p2])))
    (hQe : Odd Q.length) (hQ3 : 3 ≤ Q.length) :
    let S : Set V := {v | (∃ i, 2 ≤ i ∧ C[i]? = some v) ∧
      ((∀ q ∈ Q.dropLast, G.Adj v q) ∨ (∀ q ∈ Q.tail, G.Adj v q))}
    S.Subsingleton ∧ ∀ v ∈ S, C[2]? = some v ∨ C.getLast? = some v := by
  intro S
  set m := C.length with hm
  set n := Q.length with hn
  have hc := IHole_of_isHole hC p1
  have hq := IP_of_isInducedPath hQ p1
  have hLlen : (p1 :: (Q ++ [p2])).length - 1 = n + 1 := by simp [n]
  rw [hLlen] at hq
  set q : ℕ → V := fun t => (p1 :: (Q ++ [p2])).getD t p1 with hqdef
  set c : ℕ → V := fun t => C.getD t p1 with hcdef
  have hqQ : ∀ j (hj : j < n), q (j + 1) = Q[j] := by
    intro j hj
    simp only [q, List.getD_cons_succ]
    rw [getD_eq_getElem' p1 (by simp; omega), List.getElem_append_left]
  have K : Cfg G c m q n :=
    { hole := hc
      m6 := h6
      anti := hq
      q0 := by simp only [q, c, List.getD_cons_zero]; exact (getD_of_getElem? hp1).symm
      q1 := by
        simp only [q, c, List.getD_cons_succ]
        rw [getD_of_getElem? hp2]
        rw [getD_eq_getElem' p1 (by simp [n]), List.getElem_append_right (by simp [n])]
        simp [n]
      nodd := hQe
      n3 := hQ3 }
  have toS : ∀ v ∈ S, ∃ i, 2 ≤ i ∧ i < m ∧ c i = v ∧ inS G c q n i := by
    intro v hv
    obtain ⟨⟨i, hi2, hi⟩, hY⟩ := hv
    obtain ⟨hiC, hci⟩ := List.getElem?_eq_some_iff.mp hi
    have hcv : c i = v := by simp only [c]; rw [getD_eq_getElem' p1 hiC]; exact hci
    refine ⟨i, hi2, hiC, hcv, ?_⟩
    rcases hY with h | h
    · left
      intro t h1 h2
      rw [hcv]
      apply h
      have e := hqQ (t - 1) (by omega)
      rw [show t - 1 + 1 = t by omega] at e
      rw [e, ← List.getElem_dropLast (by simp [n]; omega)]
      exact List.getElem_mem _
    · right
      intro t h1 h2
      rw [hcv]
      apply h
      have e := hqQ (t - 1) (by omega)
      rw [show t - 1 + 1 = t by omega] at e
      rw [e]
      have : Q.tail[t - 2]'(by simp [n]; omega) = Q[t - 1] := by
        rw [List.getElem_tail]; congr 1; omega
      rw [← this]
      exact List.getElem_mem _
  refine ⟨fun v hv w hw => ?_, fun v hv => ?_⟩
  · obtain ⟨i, hi2, him, rfl, hSi⟩ := toS v hv
    obtain ⟨j, hj2, hjm, rfl, hSj⟩ := toS w hw
    rw [(core156 hG K i j hi2 him hj2 hjm hSi hSj).1]
  · obtain ⟨i, hi2, him, rfl, hSi⟩ := toS v hv
    rcases (core156 hG K i i hi2 him hi2 him hSi hSi).2 with rfl | rfl
    · left
      rw [getElem?_getD_of_lt p1 him]
    · right
      rw [List.getLast?_eq_getElem?, ← hm, getElem?_getD_of_lt p1 him]
