-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.partS_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:31:33.317178+00:00
-- url     : https://prove2.me/submissions/561e31e6-1ef1-4902-8e06-8e8f7200a563

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RS3_F2
open RecoveryStorage3SUM.Variant RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Adaptive

noncomputable def PS (d : List ℤ) : Finset (List ℤ) := d.permutations.toFinset

lemma mem_PS (d m : List ℤ) : m ∈ PS d ↔ m.Perm d := by
  simp [PS, List.mem_permutations]

lemma card_PS (d : List ℤ) (hd : d.Nodup) : (PS d).card = d.length.factorial := by
  rw [PS, List.toFinset_card_of_nodup (List.nodup_permutations d hd), List.length_permutations]

lemma PS_congr {d e : List ℤ} (h : d.Perm e) : PS d = PS e := by
  ext m; simp only [mem_PS]; exact ⟨fun h1 => h1.trans h, fun h1 => h1.trans h.symm⟩

lemma sum_PS_cons (d : List ℤ) (hd : d.Nodup) (hne : d ≠ []) (f : List ℤ → ℝ) :
    ∑ m ∈ PS d, f m = ∑ x ∈ d.toFinset, ∑ m ∈ PS (d.erase x), f (x :: m) := by
  have hset : PS d = d.toFinset.biUnion (fun x => (PS (d.erase x)).image (List.cons x)) := by
    ext m
    simp only [mem_PS, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image]
    constructor
    · intro hm
      cases m with
      | nil => exact absurd (List.Perm.nil_eq hm).symm hne
      | cons x m' =>
        have hx : x ∈ d := hm.subset (List.mem_cons_self ..)
        exact ⟨x, hx, m', (hm.trans (List.perm_cons_erase hx)).cons_inv, rfl⟩
    · rintro ⟨x, hx, m', hm', rfl⟩
      exact (hm'.cons x).trans (List.perm_cons_erase hx).symm
  rw [hset, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_image]
    intro a _ b _ h; exact List.cons_injective h
  · intro x _ y _ hxy
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨b, _, hb⟩ := h2
    exact hxy (List.cons.inj hb).1.symm

lemma sum_range_getElem {α : Type} [DecidableEq α] (d : List α) (hd : d.Nodup) (F : α → ℝ) :
    ∑ v ∈ Finset.range d.length, (if h : v < d.length then F d[v] else 0) = ∑ x ∈ d.toFinset, F x := by
  refine Finset.sum_bij' (fun v hv => d[v]'(Finset.mem_range.mp hv)) (fun x _ => d.idxOf x)
    ?_ ?_ ?_ ?_ ?_
  · intro v hv; simp
  · intro x hx; simpa [List.idxOf_lt_length_iff] using hx
  · intro v hv; exact hd.idxOf_getElem _ _
  · intro x hx; simp
  · intro v hv; simp [Finset.mem_range.mp hv]

lemma swap_perm (l : List ℤ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length) :
    (swapL l i j).Perm l := by
  unfold swapL
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  exact List.set_set_perm hi hj

lemma swap_take (l : List ℤ) (t v : ℕ) (h : t + v < l.length) :
    (swapL l t (t + v)).take (t + 1) = l.take t ++ [l[t + v]] := by
  apply List.ext_getElem
  · simp [swapL]; omega
  · intro i h1 h2
    have hi : i < t + 1 := by simp at h1; omega
    simp only [swapL, List.getElem_take, List.getElem_set, List.getD_eq_getElem _ _ h,
      List.getD_eq_getElem _ _ (show t < l.length by omega)]
    rcases Nat.lt_or_ge i t with hit | hit
    · rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_take]
      split_ifs <;> first | omega | rfl
    · have : i = t := by omega
      subst this
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_take, List.getElem_singleton]
      split_ifs <;> first | omega | (simp_all) | rfl

lemma fy_law : ∀ (k : ℕ) (l : List ℤ) (t : ℕ), l.length = t + k → l.Nodup → ∀ g : List ℤ → ℝ,
    (fySteps k l t).expect g = (∑ m ∈ PS (l.drop t), g (l.take t ++ m)) / k.factorial := by
  intro k
  induction k with
  | zero =>
    intro l t hlen _ g
    have : l.drop t = [] := by simp; omega
    rw [this]
    simp [fySteps, Sampler.expect, PS, show l.take t = l from List.take_of_length_le (by omega)]
  | succ k ih =>
    intro l t hlen hnd g
    set d := l.drop t with hd
    have hdlen : d.length = k + 1 := by simp [hd]; omega
    have hdnd : d.Nodup := hnd.sublist (List.drop_sublist _ _)
    have hstep : ∀ v ∈ Finset.range (k + 1), (fySteps k (swapL l t (t + v)) (t + 1)).expect g =
        (if h : v < d.length then
          (∑ m ∈ PS (d.erase d[v]), g (l.take t ++ d[v] :: m)) / k.factorial else 0) := by
      intro v hv
      have hv' : v < k + 1 := Finset.mem_range.mp hv
      have htv : t + v < l.length := by omega
      have hperm := swap_perm l t (t + v) (by omega) htv
      have hlen' : (swapL l t (t + v)).length = (t + 1) + k := by rw [hperm.length_eq]; omega
      rw [ih _ _ hlen' (hperm.nodup_iff.mpr hnd), dif_pos (by omega), swap_take l t v htv]
      have hx : l[t + v] = d[v] := by simp [hd]
      have hdrop : ((swapL l t (t + v)).drop (t + 1)).Perm (d.erase d[v]) := by
        have h1 : (l.take t ++ [l[t + v]] ++ (swapL l t (t + v)).drop (t + 1)).Perm
            (l.take t ++ d) := by
          rw [← swap_take l t v htv, List.take_append_drop, hd, List.take_append_drop]
          exact hperm
        rw [List.append_assoc, List.perm_append_left_iff, List.singleton_append, hx] at h1
        exact (h1.trans (List.perm_cons_erase (List.getElem_mem _))).cons_inv
      rw [PS_congr hdrop, hx]
      simp
    simp only [fySteps, Sampler.expect, show l.length - t = k + 1 by omega, Nat.add_one_ne_zero,
      if_false]
    rw [Finset.sum_congr rfl hstep, ← hdlen,
      sum_range_getElem d hdnd (fun x => (∑ m ∈ PS (d.erase x), g (l.take t ++ x :: m)) / k.factorial),
      ← Finset.sum_div, ← sum_PS_cons d hdnd (by rintro h; simp [h] at hdlen) (fun m => g (l.take t ++ m)),
      hdlen, Nat.factorial_succ]
    push_cast
    rw [div_div, mul_comm]

lemma fy_full (l : List ℤ) (hl : l.Nodup) (g : List ℤ → ℝ) :
    (fySteps l.length l 0).expect g = unifAvg (PS l) g := by
  rw [fy_law l.length l 0 (by simp) hl g, unifAvg, card_PS l hl]
  simp

lemma avg_fiber {X Y : Type} [DecidableEq Y] (D : Finset X) (S : Finset Y) (Φ : X → Y)
    (hD : D.Nonempty) (hmap : ∀ x ∈ D, Φ x ∈ S)
    (hfib : ∀ y ∈ S, ∀ y' ∈ S, (D.filter (Φ · = y)).card ≤ (D.filter (Φ · = y')).card)
    (g : Y → ℝ) : (∑ x ∈ D, g (Φ x)) / D.card = unifAvg S g := by
  obtain ⟨x0, hx0⟩ := hD
  set c := (D.filter (Φ · = Φ x0)).card with hc
  have hS0 : Φ x0 ∈ S := hmap x0 hx0
  have hcy : ∀ y ∈ S, (D.filter (Φ · = y)).card = c := fun y hy =>
    le_antisymm (hfib y hy _ hS0) (hfib _ hS0 y hy)
  have hcpos : 0 < c := Finset.card_pos.mpr ⟨x0, by simp [hx0]⟩
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨_, hS0⟩
  have hsum : ∑ x ∈ D, g (Φ x) = c * ∑ y ∈ S, g y := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_congr rfl (g := fun _ => g y) (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
      Finset.sum_const, hcy y hy, nsmul_eq_mul]
  have hcard : D.card = S.card * c := by
    rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_congr rfl hcy, Finset.sum_const, smul_eq_mul]
  rw [hsum, hcard, unifAvg]
  push_cast
  have : (c : ℝ) ≠ 0 := by positivity
  field_simp

lemma part_card {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) :
    (part π i).card = (Finset.univ.filter fun a : A => π a = i).card := by
  unfold part
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.attach_eq_univ]

lemma modset_lower (n L i : ℕ) (hL : 0 < L) (hi : i < L) :
    n / L ≤ ((Finset.range n).filter fun j => j % L = i).card := by
  have h := Finset.card_le_card_of_injOn (s := Finset.range (n / L))
    (t := (Finset.range n).filter fun j => j % L = i) (fun q => q * L + i) ?_ ?_
  · simpa using h
  · intro q hq
    simp only [Finset.coe_range, Set.mem_Iio] at hq
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    refine ⟨?_, ?_⟩
    · have h1 : (q + 1) * L ≤ n / L * L := Nat.mul_le_mul_right _ hq
      have h2 : n / L * L ≤ n := Nat.div_mul_le_self _ _
      nlinarith
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  · intro q _ q' _ hqq
    simp only at hqq
    have : q * L = q' * L := by omega
    exact Nat.eq_of_mul_eq_mul_right hL this

lemma modset_upper (n L i : ℕ) (hL : 0 < L) :
    ((Finset.range n).filter fun j => j % L = i).card ≤ (n + L - 1) / L := by
  have h := Finset.card_le_card_of_injOn (t := Finset.range ((n + L - 1) / L))
    (s := (Finset.range n).filter fun j => j % L = i) (fun j => j / L) ?_ ?_
  · simpa using h
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hj
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hL]
    have : j / L * L ≤ j := Nat.div_mul_le_self _ _
    rw [Nat.add_mul, one_mul]
    omega
  · intro j hj j' hj' hjj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hj hj'
    simp only at hjj
    have e1 := Nat.div_add_mod j L
    have e2 := Nat.div_add_mod j' L
    rw [hjj, hj.2] at e1
    rw [hj'.2] at e2
    omega

/-- labels list -/
def rL (L : ℕ) : List ℤ := (List.range L).map fun i : ℕ => (i : ℤ)

lemma rL_eq (L : ℕ) : ((List.range L).map fun i => (i : ℤ)) = rL L := by
  simp only [rL]
  generalize List.range L = l
  induction l with
  | nil => rfl
  | cons a l ih => simp_all

lemma rL_nodup (L : ℕ) : (rL L).Nodup :=
  List.Nodup.map (fun a b h => by exact_mod_cast h) List.nodup_range

lemma mem_rL (L : ℕ) (z : ℤ) : z ∈ rL L ↔ 0 ≤ z ∧ z < L := by
  simp only [rL, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨z.toNat, by omega, by omega⟩

lemma rho_facts {L : ℕ} {ρ : List ℤ} (hρ : ρ ∈ PS (rL L)) :
    ρ.length = L ∧ ρ.Nodup ∧ (∀ z ∈ ρ, 0 ≤ z ∧ z < L) := by
  rw [mem_PS] at hρ
  refine ⟨by rw [hρ.length_eq]; simp [rL], hρ.nodup_iff.mpr (rL_nodup L), fun z hz => ?_⟩
  exact (mem_rL L z).mp (hρ.subset hz)

lemma label_spec (L : ℕ) (hL : 0 < L) (σ ρ : List ℤ) (hρ : ρ ∈ PS (rL L)) (a : ℤ) (i : Fin L) :
    labelOf L hL σ ρ a = i ↔ σ.idxOf a % L = ρ.idxOf (i : ℤ) := by
  obtain ⟨hlen, hnd, hmem⟩ := rho_facts hρ
  have hj : σ.idxOf a % L < ρ.length := by rw [hlen]; exact Nat.mod_lt _ hL
  have hz := hmem _ (List.getElem_mem hj)
  have hi : ((i : ℕ) : ℤ) ∈ ρ := by
    rw [mem_PS] at hρ; exact hρ.symm.subset ((mem_rL L _).mpr ⟨by omega, by exact_mod_cast i.2⟩)
  unfold labelOf
  rw [Fin.ext_iff]
  simp only
  rw [List.getD_eq_getElem _ _ hj, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro h
    have : ρ[σ.idxOf a % L] = ((i : ℕ) : ℤ) := by omega
    rw [← this, hnd.idxOf_getElem]
  · intro h
    have : ρ[σ.idxOf a % L] = ((i : ℕ) : ℤ) := by
      simp only [h]; exact List.getElem_idxOf _
    omega

lemma balanced_label (as : List ℤ) (has : as.Nodup) (L : ℕ) (hL : 0 < L) (σ ρ : List ℤ)
    (hσ : σ ∈ PS as) (hρ : ρ ∈ PS (rL L)) :
    IsBalanced (fun a : as.toFinset => labelOf L hL σ ρ a.1) := by
  intro i
  obtain ⟨hlen, _, _⟩ := rho_facts hρ
  rw [mem_PS] at hσ
  have hσnd : σ.Nodup := hσ.nodup_iff.mpr has
  have hAc : as.toFinset.card = σ.length := by
    rw [List.toFinset_card_of_nodup has, hσ.length_eq]
  have hi : ((i : ℕ) : ℤ) ∈ ρ := by
    rw [mem_PS] at hρ; exact hρ.symm.subset ((mem_rL L _).mpr ⟨by omega, by exact_mod_cast i.2⟩)
  have hjL : ρ.idxOf ((i : ℕ) : ℤ) < L := by have := List.idxOf_lt_length_of_mem hi; omega
  have hc : (part (fun a : as.toFinset => labelOf L hL σ ρ a.1) i).card =
      ((Finset.range as.toFinset.card).filter fun t => t % L = ρ.idxOf ((i : ℕ) : ℤ)).card := by
    rw [part_card]
    apply Finset.card_bij (fun a _ => σ.idxOf a.1)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, (label_spec L hL σ ρ hρ a.1 i).mp ha⟩
      rw [hAc]
      exact List.idxOf_lt_length_of_mem (hσ.symm.subset (List.mem_toFinset.mp a.2))
    · intro a _ b _ h
      exact Subtype.ext ((List.idxOf_inj (hσ.symm.subset (List.mem_toFinset.mp a.2))).mp h)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht
      have htl : t < σ.length := hAc ▸ ht.1
      refine ⟨⟨σ[t], List.mem_toFinset.mpr (hσ.subset (List.getElem_mem htl))⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [label_spec L hL σ ρ hρ _ i, hσnd.idxOf_getElem]
        exact ht.2
      · exact hσnd.idxOf_getElem _ _
  rw [hc]
  exact ⟨modset_lower _ _ _ hL hjL, modset_upper _ _ _ hL⟩

/-- size of a part -/
noncomputable def sz {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) : ℕ :=
  (Finset.univ.filter fun a : A => π a = i).card

lemma sz_dich {A : Finset ℤ} {L : ℕ} (hL : 0 < L) (π : A → Fin L) (hπ : IsBalanced π) (i : Fin L) :
    sz π i = A.card / L ∨ sz π i = A.card / L + 1 := by
  have h := hπ i
  rw [part_card] at h
  have hup : (A.card + L - 1) / L < A.card / L + 2 := by
    rw [Nat.div_lt_iff_lt_mul hL]
    have h1 := Nat.div_add_mod A.card L
    have h2 := Nat.mod_lt A.card hL
    rw [Nat.add_mul, Nat.mul_comm (A.card / L) L]
    generalize L * (A.card / L) = P at *
    generalize A.card % L = r at *
    omega
  unfold sz
  omega

lemma sz_sum {A : Finset ℤ} {L : ℕ} (π : A → Fin L) : ∑ i, sz π i = A.card := by
  unfold sz
  rw [← Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_univ (π a)), Finset.card_univ,
    Fintype.card_coe]

lemma count_formula {A : Finset ℤ} {L : ℕ} (hL : 0 < L) (π : A → Fin L) (hπ : IsBalanced π)
    (c : ℕ) : (Finset.univ.filter fun i => sz π i = c).card =
      if c = A.card / L + 1 then A.card - A.card / L * L
      else if c = A.card / L then L - (A.card - A.card / L * L) else 0 := by
  obtain ⟨q, hq⟩ : ∃ q, q = A.card / L := ⟨_, rfl⟩
  rw [← hq]
  have hd : ∀ i, sz π i = q ∨ sz π i = q + 1 := by rw [hq]; exact sz_dich hL π hπ
  have h1 : ∑ i, sz π i = ∑ i, (q + if sz π i = q + 1 then 1 else 0) :=
    Finset.sum_congr rfl fun i _ => by rcases hd i with h | h <;> simp [h]
  rw [sz_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_boole, smul_eq_mul] at h1
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => sz π i = q + 1)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (Finset.univ.filter fun i => ¬ sz π i = q + 1) =
      Finset.univ.filter fun i => sz π i = q :=
    Finset.filter_congr fun i _ => by rcases hd i with h | h <;> simp [h]
  rw [h3] at h2
  push_cast at h1
  split_ifs with hc hc'
  · subst c; rw [mul_comm] at h1; generalize q * L = P at *; omega
  · subst c; rw [mul_comm] at h1; generalize q * L = P at *; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    rcases hd i with h' | h' <;> omega

lemma exists_conj {A : Finset ℤ} {L : ℕ} (hL : 0 < L) (π π' : A → Fin L) (hπ : IsBalanced π)
    (hπ' : IsBalanced π') : ∃ (α : A ≃ A) (β : Fin L ≃ Fin L), ∀ a, π' (α a) = β (π a) := by
  classical
  let e : ∀ c, {i // sz π i = c} ≃ {i // sz π' i = c} := fun c =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, count_formula hL π hπ, count_formula hL π' hπ'])
  let β := Equiv.ofFiberEquiv e
  have hβ : ∀ i, sz π' (β i) = sz π i := Equiv.ofFiberEquiv_map e
  let e' : ∀ c, {a // β (π a) = c} ≃ {a // π' a = c} := fun c =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      have : (Finset.univ.filter fun a => β (π a) = c) = Finset.univ.filter fun a => π a = β.symm c :=
        Finset.filter_congr fun a _ => β.eq_symm_apply.symm
      rw [this]
      have h := hβ (β.symm c)
      rw [Equiv.apply_symm_apply] at h
      unfold sz at h
      rw [h])
  exact ⟨Equiv.ofFiberEquiv e', β, Equiv.ofFiberEquiv_map e'⟩

lemma idxOf_map_inj (f : ℤ → ℤ) (a : ℤ) : ∀ σ : List ℤ, (∀ x ∈ σ, f x = f a → x = a) →
    (σ.map f).idxOf (f a) = σ.idxOf a := by
  intro σ
  induction σ with
  | nil => intro _; simp
  | cons b σ ih =>
    intro h
    by_cases hb : b = a
    · subst hb; simp
    · have hfb : f b ≠ f a := fun e => hb (h b (List.mem_cons_self ..) e)
      simp only [List.map_cons, List.idxOf_cons]
      rw [beq_false_of_ne hfb, beq_false_of_ne hb, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- relabeling of label values -/
def βz {L : ℕ} (β : Fin L ≃ Fin L) (z : ℤ) : ℤ :=
  if h : 0 ≤ z ∧ z < L then ((β ⟨z.toNat, by omega⟩ : ℕ) : ℤ) else z

/-- relabeling of elements -/
def αz {A : Finset ℤ} (α : A ≃ A) (z : ℤ) : ℤ :=
  if h : z ∈ A then ((α ⟨z, h⟩ : A) : ℤ) else z

lemma αz_mem {A : Finset ℤ} (α : A ≃ A) (a : A) : αz α a.1 = (α a).1 := by
  simp [αz]

lemma αz_inv {A : Finset ℤ} (α : A ≃ A) (z : ℤ) (hz : z ∈ A) : αz α.symm (αz α z) = z := by
  simp [αz, hz]

lemma βz_inv {L : ℕ} (β : Fin L ≃ Fin L) (z : ℤ) (hz : 0 ≤ z ∧ z < L) :
    βz β.symm (βz β z) = z := by
  have h1 : 0 ≤ ((β ⟨z.toNat, by omega⟩ : ℕ) : ℤ) ∧ ((β ⟨z.toNat, by omega⟩ : ℕ) : ℤ) < L :=
    ⟨by positivity, by exact_mod_cast (β _).2⟩
  unfold βz
  rw [dif_pos hz, dif_pos h1]
  simp only [Int.toNat_natCast, Fin.eta, Equiv.symm_apply_apply]
  omega

lemma label_map_rho (L : ℕ) (hL : 0 < L) (σ ρ : List ℤ) (hρ : ρ ∈ PS (rL L))
    (β : Fin L ≃ Fin L) (b : ℤ) :
    labelOf L hL σ (ρ.map (βz β)) b = β (labelOf L hL σ ρ b) := by
  obtain ⟨hlen, _, hmem⟩ := rho_facts hρ
  have hj : σ.idxOf b % L < ρ.length := by rw [hlen]; exact Nat.mod_lt _ hL
  have hz := hmem _ (List.getElem_mem hj)
  have hlab : labelOf L hL σ ρ b = ⟨(ρ[σ.idxOf b % L]).toNat, by omega⟩ := by
    apply Fin.ext
    show (ρ.getD (σ.idxOf b % L) 0).toNat % L = _
    rw [List.getD_eq_getElem _ _ hj, Nat.mod_eq_of_lt (by omega)]
  rw [hlab]
  apply Fin.ext
  show ((ρ.map (βz β)).getD (σ.idxOf b % L) 0).toNat % L = _
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  unfold βz
  rw [dif_pos hz]
  simp only [Int.toNat_natCast]
  exact Nat.mod_eq_of_lt (β _).2

lemma labelOf_congr (L : ℕ) (hL : 0 < L) (σ σ' ρ : List ℤ) (a a' : ℤ)
    (h : σ.idxOf a = σ'.idxOf a') : labelOf L hL σ ρ a = labelOf L hL σ' ρ a' := by
  apply Fin.ext
  show (ρ.getD (σ.idxOf a % L) 0).toNat % L = (ρ.getD (σ'.idxOf a' % L) 0).toNat % L
  rw [h]

lemma map_perm_self (l : List ℤ) (hl : l.Nodup) (f : ℤ → ℤ) (hf : ∀ x ∈ l, f x ∈ l)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Perm l := by
  have hnd : (l.map f).Nodup := hl.map_on hinj
  apply List.perm_of_nodup_nodup_toFinset_eq hnd hl
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [List.mem_toFinset, List.mem_map] at hz ⊢
    obtain ⟨x, hx, rfl⟩ := hz
    exact hf x hx
  · rw [List.toFinset_card_of_nodup hl, List.toFinset_card_of_nodup hnd, List.length_map]

lemma map_leftinv (l : List ℤ) (f f' : ℤ → ℤ) (h : ∀ z ∈ l, f' (f z) = z) : (l.map f).map f' = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun z hz => h z hz

lemma fib_le (as : List ℤ) (has : as.Nodup) (L : ℕ) (hL : 0 < L)
    (π π' : as.toFinset → Fin L) (hπ : IsBalanced π) (hπ' : IsBalanced π') :
    ((PS as ×ˢ PS (rL L)).filter
        (fun x : List ℤ × List ℤ => (fun a : as.toFinset => labelOf L hL x.1 x.2 a.1) = π)).card ≤
      ((PS as ×ˢ PS (rL L)).filter
        (fun x : List ℤ × List ℤ => (fun a : as.toFinset => labelOf L hL x.1 x.2 a.1) = π')).card := by
  obtain ⟨α, β, hαβ⟩ := exists_conj hL π π' hπ hπ'
  have hαA : ∀ z ∈ as, αz α z ∈ as := fun z hz => by
    have h' : z ∈ as.toFinset := List.mem_toFinset.mpr hz
    rw [show z = (⟨z, h'⟩ : as.toFinset).1 from rfl, αz_mem]
    exact List.mem_toFinset.mp (α _).2
  have hαinj : ∀ x ∈ as, ∀ y ∈ as, αz α x = αz α y → x = y := fun x hx y hy h => by
    rw [← αz_inv α x (List.mem_toFinset.mpr hx), ← αz_inv α y (List.mem_toFinset.mpr hy), h]
  have hβR : ∀ z ∈ rL L, βz β z ∈ rL L := fun z hz => by
    rw [mem_rL] at hz ⊢
    unfold βz; rw [dif_pos hz]
    exact ⟨by positivity, by exact_mod_cast (β _).2⟩
  have hβinj : ∀ x ∈ rL L, ∀ y ∈ rL L, βz β x = βz β y → x = y := fun x hx y hy h => by
    rw [← βz_inv β x ((mem_rL L x).mp hx), ← βz_inv β y ((mem_rL L y).mp hy), h]
  refine Finset.card_le_card_of_injOn
    (fun x => (x.1.map (αz α), x.2.map (βz β))) ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have h1' := (mem_PS _ _).mp h1
    refine ⟨⟨(mem_PS _ _).mpr ((h1'.map _).trans (map_perm_self as has _ hαA hαinj)),
      (mem_PS _ _).mpr ((((mem_PS _ _).mp h2).map _).trans
        (map_perm_self (rL L) (rL_nodup L) _ hβR hβinj))⟩, ?_⟩
    funext b
    obtain ⟨a, rfl⟩ := α.surjective b
    rw [hαβ, ← h3, ← αz_mem, label_map_rho L hL _ _ h2]
    congr 1
    apply labelOf_congr
    rw [idxOf_map_inj]
    intro y hy hya
    have hy' : y ∈ as := h1'.subset hy
    exact hαinj y hy' a.1 (List.mem_toFinset.mp a.2) hya
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hx hy
    have hl : ∀ z : List ℤ × List ℤ, z.1 ∈ PS as ∧ z.2 ∈ PS (rL L) →
        ((z.1.map (αz α)).map (αz α.symm), (z.2.map (βz β)).map (βz β.symm)) = z := by
      rintro z ⟨hz1, hz2⟩
      refine Prod.ext (map_leftinv _ _ _ fun w hw => αz_inv α w ?_)
        (map_leftinv _ _ _ fun w hw => βz_inv β w ?_)
      · exact List.mem_toFinset.mpr (((mem_PS _ _).mp hz1).subset hw)
      · exact (mem_rL L w).mp (((mem_PS _ _).mp hz2).subset hw)
    rw [← hl x hx.1, ← hl y hy.1]
    simp only [Prod.mk.injEq] at hxy
    rw [hxy.1, hxy.2]

lemma expect_map {α β : Type} (f : α → β) (s : Sampler α) (g : β → ℝ) :
    (s.map f).expect g = s.expect (fun a => g (f a)) := by
  unfold Sampler.map; rw [Sampler.expect_bind]; rfl

lemma unifAvg_prod {X Y : Type} (S : Finset X) (T : Finset Y) (h : X × Y → ℝ) :
    unifAvg (S ×ˢ T) h = unifAvg S (fun x => unifAvg T (fun y => h (x, y))) := by
  simp only [unifAvg, Finset.sum_product, Finset.card_product, ← Finset.sum_div, div_div]
  push_cast; rw [mul_comm]

theorem main (as : List ℤ) (has : as.Nodup) (L : ℕ) (hL : 0 < L)
    (g : (as.toFinset → Fin L) → ℝ) :
    (partS as L hL).expect g = unifAvg (balancedSpace as.toFinset L) g := by
  have hR : ∀ h : List ℤ → ℝ, (fySteps L (rL L) 0).expect h = unifAvg (PS (rL L)) h := by
    intro h
    have hlen : (rL L).length = L := by simp [rL]
    have := fy_full (rL L) (rL_nodup L) h
    rwa [hlen] at this
  unfold partS
  rw [Sampler.expect_bind]
  simp only [expect_map]
  simp only [rL_eq]
  simp only [hR]
  rw [fy_full as has, ← unifAvg_prod (PS as) (PS (rL L))
    (fun x => g (fun a => labelOf L hL x.1 x.2 a.1)), unifAvg]
  classical
  refine avg_fiber _ _ (fun x : List ℤ × List ℤ => fun a : as.toFinset => labelOf L hL x.1 x.2 a.1)
    ⟨(as, rL L), Finset.mem_product.mpr ⟨(mem_PS _ _).mpr (List.Perm.refl _),
      (mem_PS _ _).mpr (List.Perm.refl _)⟩⟩ ?_ ?_ g
  · intro x hx
    rw [Finset.mem_product] at hx
    simp only [balancedSpace, Finset.mem_filter, Finset.mem_univ, true_and]
    exact balanced_label as has L hL x.1 x.2 hx.1 hx.2
  · intro y hy y' hy'
    simp only [balancedSpace, Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
    convert fib_le as has L hL y y' hy hy'

end RS3_F2

open RecoveryStorage3SUM.Variant RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.Adaptive in
theorem solution (as : List ℤ) (has : as.Nodup) (L : ℕ) (hL : 0 < L)
    (g : (as.toFinset → Fin L) → ℝ) :
    (partS as L hL).expect g = unifAvg (balancedSpace as.toFinset L) g :=
  RS3_F2.main as has L hL g
