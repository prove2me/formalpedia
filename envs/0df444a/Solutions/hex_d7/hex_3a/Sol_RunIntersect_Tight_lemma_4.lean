-- Prove2me | solution 1 for RunIntersect.Tight.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:10:48.736031+00:00
-- url     : https://prove2.me/submissions/5c551a49-9510-4a75-b093-5779c403e183

import Mathlib
import Definitions.hex_6f.hex_83.Def_RunIntersect_Tight_Setting
set_option autoImplicit false
namespace RunIntersect.Tight
variable {α : Type*} [DecidableEq α]

def NoCyc (E : Finset (Finset α)) : Prop :=
  ∀ (t : ℕ) (v : Fin t → α) (e : Fin t → Finset α), 3 ≤ t → Function.Injective v →
    Function.Injective e → (∀ i, e i ∈ E) →
    (∀ i j, v i ∈ e j ↔ (j = i ∨ (j.val + 1) % t = i.val)) → False

def Ear (E : Finset (Finset α)) (e : Finset α) : Prop :=
  e ∈ E ∧ ∃ f ∈ E, f ≠ e ∧ ∀ x ∈ e, (∃ h ∈ E, h ≠ e ∧ x ∈ h) → x ∈ f

omit [DecidableEq α] in
theorem NoCyc.mono {E F : Finset (Finset α)} (h : NoCyc F) (hs : E ⊆ F) : NoCyc E :=
  fun t v e h3 hv he hm hc => h t v e h3 hv he (fun i => hs (hm i)) hc

def PR (E : Finset (Finset α)) (e f : Finset α) : Prop :=
  f ≠ e ∧ ∃ a : α, ∀ h ∈ E, a ∈ h ↔ (h = e ∨ h = f)

def walkSeq {T : Type*} (g : T → T → T) (e0 : T) : ℕ → T
  | 0 => e0
  | 1 => g e0 e0
  | (n+2) => g (walkSeq g e0 (n+1)) (walkSeq g e0 n)

theorem mod_succ_aux (t x : ℕ) (hx : x < t) : (x + 1) % t = if x + 1 < t then x + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : x + 1 = t := by omega
    rw [this, Nat.mod_self]

theorem mod_pred_aux (t k : ℕ) (hk : k < t) : (k + t - 1) % t = if k = 0 then t - 1 else k - 1 := by
  split_ifs with h
  · subst h
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · have : k + t - 1 = (k - 1) + t := by omega
    rw [this, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem cycle_of_deg (E : Finset (Finset α)) (hne : E.Nonempty)
    (h : ∀ e ∈ E, ∀ p : Finset α, ∃ f ∈ E, PR E e f ∧ f ≠ p) : ¬ NoCyc E := by
  intro hE
  have hstep : ∀ (e p : E), ∃ f : E, PR E e.1 f.1 ∧ f ≠ p := by
    intro e p
    obtain ⟨f, hfE, hPR, hfp⟩ := h e.1 e.2 p.1
    exact ⟨⟨f, hfE⟩, hPR, fun he => hfp (congrArg Subtype.val he)⟩
  choose g hgR hgp using hstep
  obtain ⟨e0, he0⟩ := hne
  set a : ℕ → E := walkSeq g ⟨e0, he0⟩ with ha
  have ha0 : ∀ m, a (m + 2) = g (a (m + 1)) (a m) := fun m => rfl
  have hPR : ∀ m, PR E (a m).1 (a (m + 1)).1 := by
    intro m
    rcases m with _ | m
    · exact hgR _ _
    · exact hgR _ _
  have hback : ∀ m, a (m + 2) ≠ a m := fun m => hgp _ _
  -- pigeonhole
  obtain ⟨x, y, hxy, hxy'⟩ := Finite.exists_ne_map_eq_of_infinite a
  have hex : ∃ j, ∃ i, i < j ∧ a i = a j := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨y, x, h, hxy'⟩
    · exact ⟨x, y, h, hxy'.symm⟩
  classical
  obtain ⟨j0, ⟨i0, hi0, hij⟩, hmin⟩ : ∃ j0, (∃ i, i < j0 ∧ a i = a j0) ∧
      ∀ j < j0, ¬ ∃ i, i < j ∧ a i = a j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  set t := j0 - i0 with ht
  have hj0 : j0 = i0 + t := by omega
  have ht1 : 1 ≤ t := by omega
  have hinj : ∀ m m', m < t → m' < t → a (i0 + m) = a (i0 + m') → m = m' := by
    intro m m' hm hm' heq
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact hmin (i0 + m') (by omega) ⟨i0 + m, by omega, heq⟩
    · exact hmin (i0 + m) (by omega) ⟨i0 + m', by omega, heq.symm⟩
  have ht3 : 3 ≤ t := by
    by_contra hlt
    have : t = 1 ∨ t = 2 := by omega
    rcases this with h1 | h2
    · have h1' : a (i0 + 1) = a i0 := by
        have := hij.symm; rw [hj0, h1] at this; exact this
      exact (hPR i0).1 (by rw [h1'])
    · have h2' : a (i0 + 2) = a i0 := by
        have := hij.symm; rw [hj0, h2] at this; exact this
      exact hback i0 h2'
  have ht0 : 0 < t := by omega
  -- periodic sequence
  let w : ℕ → E := fun m => a (i0 + m % t)
  have hper : a (i0 + t) = a i0 := by rw [← hj0]; exact hij.symm
  have hw1 : ∀ m, w (m + 1) = a (i0 + m % t + 1) := by
    intro m
    have hr : m % t < t := Nat.mod_lt _ ht0
    show a (i0 + (m + 1) % t) = _
    rw [← Nat.mod_add_mod, mod_succ_aux t _ hr]
    split_ifs with hh
    · rfl
    · have : m % t + 1 = t := by omega
      rw [add_assoc, this, hper]; rfl
  have hwk : ∀ k, k < t → w k = a (i0 + k) := by
    intro k hk; show a (i0 + k % t) = _; rw [Nat.mod_eq_of_lt hk]
  have hwinj : ∀ x y, w x = w y → x % t = y % t := by
    intro x y hxy
    exact hinj _ _ (Nat.mod_lt _ ht0) (Nat.mod_lt _ ht0) hxy
  have hPRw : ∀ m, PR E (w m).1 (w (m + 1)).1 := by
    intro m
    rw [hw1]
    have := hPR (i0 + m % t)
    simpa [w, add_assoc] using this
  choose c hc using fun m => (hPRw m).2
  have hmod : ∀ k l : ℕ, k < t → l < t → ((l + 1) % t = k ↔ l = (k + t - 1) % t) := by
    intro k l hk hl
    rw [mod_succ_aux t l hl, mod_pred_aux t k hk]
    split_ifs <;> omega
  have hmod2 : ∀ k : ℕ, k < t → (((k + t - 1) % t) + 1) % t = k := by
    intro k hk
    rw [hmod k ((k + t - 1) % t) hk (Nat.mod_lt _ ht0)]
  have heqw : ∀ x y, (w x).1 = (w y).1 ↔ x % t = y % t := by
    intro x y
    constructor
    · intro h; exact hwinj x y (Subtype.ext h)
    · intro h; show ((a (i0 + x % t)) : Finset α) = (a (i0 + y % t)); rw [h]
  have hmem : ∀ k l : Fin t, c ((k.val + t - 1) % t) ∈ (w l.val).1 ↔
      (l = k ∨ (l.val + 1) % t = k.val) := by
    intro k l
    rw [hc _ (w l.val).1 (w l.val).2, heqw, heqw, Nat.mod_eq_of_lt l.2,
      Nat.mod_eq_of_lt (Nat.mod_lt _ ht0), hmod2 k.val k.2,
      ← hmod k.val l.val k.2 l.2, or_comm]
    simp only [Fin.ext_iff]
  refine hE t (fun k => c ((k.val + t - 1) % t)) (fun k => (w k.val).1) ht3 ?_ ?_ (fun i => (w i.val).2) hmem
  · intro k k' hkk
    have hkk : c ((k.val + t - 1) % t) = c ((k'.val + t - 1) % t) := hkk
    have h1 := (hmem k k).2 (Or.inl rfl)
    have h2 := (hmem k' k').2 (Or.inl rfl)
    have h1' : c ((k'.val + t - 1) % t) ∈ (w k.val).1 := by rw [← hkk]; exact h1
    have h2' : c ((k.val + t - 1) % t) ∈ (w k'.val).1 := by rw [hkk]; exact h2
    rcases (hmem k' k).1 h1' with h | h
    · exact h
    · rcases (hmem k k').1 h2' with h' | h'
      · exact h'.symm
      · exfalso
        have hk := k.2
        have hk' := k'.2
        rw [mod_succ_aux t _ hk] at h
        rw [mod_succ_aux t _ hk'] at h'
        split_ifs at h h' <;> omega
  · intro k k' hkk
    apply Fin.ext
    have := hwinj _ _ (Subtype.ext hkk)
    rwa [Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt k'.2] at this


theorem mem_prefixUnion_full (l : List (Finset α)) (x : α) :
    x ∈ (l.foldr (· ∪ ·) ∅) ↔ ∃ y ∈ l, x ∈ y := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem two_ears_aux : ∀ n : ℕ, ∀ E : Finset (Finset α), E.card = n → NoCyc E → 2 ≤ n →
    ∃ d1 d2, d1 ≠ d2 ∧ Ear E d1 ∧ Ear E d2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hn hE h2
    by_cases hn2 : n = 2
    · subst hn2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hn
      refine ⟨a, b, hab, ⟨by simp, b, by simp, hab.symm, ?_⟩, ⟨by simp, a, by simp, hab, ?_⟩⟩
      · intro x _ ⟨h, hh, hha, hx⟩
        simp at hh
        rcases hh with rfl | rfl
        · exact absurd rfl hha
        · exact hx
      · intro x _ ⟨h, hh, hhb, hx⟩
        simp at hh
        rcases hh with rfl | rfl
        · exact hx
        · exact absurd rfl hhb
    · have hn3 : 3 ≤ n := by omega
      by_cases hex : ∃ d, Ear E d
      · obtain ⟨d, hdE, g, hgE, hgd, hg⟩ := hex
        have hc : (E.erase d).card = n - 1 := by rw [Finset.card_erase_of_mem hdE, hn]
        obtain ⟨h1, h2', hne, ⟨h1E, w1, hw1E, hw1, hw1x⟩, ⟨h2E, w2, hw2E, hw2, hw2x⟩⟩ :=
          ih (n-1) (by omega) (E.erase d) hc (hE.mono (Finset.erase_subset _ _)) (by omega)
        have key : ∀ h, h ∈ E.erase d → h ≠ g → ∀ w ∈ E.erase d, w ≠ h →
            (∀ x ∈ h, (∃ k ∈ E.erase d, k ≠ h ∧ x ∈ k) → x ∈ w) → Ear E h := by
          intro h hh hhg w hw hwh hx
          refine ⟨(Finset.mem_erase.1 hh).2, w, (Finset.mem_erase.1 hw).2, hwh, ?_⟩
          intro x hxh ⟨k, hkE, hkh, hxk⟩
          apply hx x hxh
          by_cases hkd : k = d
          · subst hkd
            have hxg := hg x hxk ⟨h, (Finset.mem_erase.1 hh).2, (Finset.mem_erase.1 hh).1, hxh⟩
            exact ⟨g, Finset.mem_erase.2 ⟨hgd, hgE⟩, fun e => hhg e.symm, hxg⟩
          · exact ⟨k, Finset.mem_erase.2 ⟨hkd, hkE⟩, hkh, hxk⟩
        by_cases hg1 : h1 = g
        · refine ⟨d, h2', ?_, ⟨hdE, g, hgE, hgd, hg⟩, key h2' h2E (fun e => hne (hg1.trans e.symm)) w2 hw2E hw2 hw2x⟩
          intro e; subst e; simp at h2E
        · refine ⟨d, h1, ?_, ⟨hdE, g, hgE, hgd, hg⟩, key h1 h1E hg1 w1 hw1E hw1 hw1x⟩
          intro e; subst e; simp at h1E
      · exfalso
        refine cycle_of_deg E (Finset.card_pos.1 (by omega)) ?_ hE
        intro e heE p
        have hc : (E.erase e).card = n - 1 := by rw [Finset.card_erase_of_mem heE, hn]
        obtain ⟨h1, h2', hne, hear1, hear2⟩ :=
          ih (n-1) (by omega) (E.erase e) hc (hE.mono (Finset.erase_subset _ _)) (by omega)
        have priv : ∀ f, Ear (E.erase e) f → PR E e f ∧ f ∈ E := by
          intro f ⟨hfE, g, hgE, hgf, hg⟩
          have hfE' := Finset.mem_erase.1 hfE
          have hx : ∃ x ∈ f, (∃ k ∈ E, k ≠ f ∧ x ∈ k) ∧ x ∉ g := by
            by_contra hcon
            apply hex
            exact ⟨f, hfE'.2, g, (Finset.mem_erase.1 hgE).2, hgf, fun x hxf hk => by
              by_contra hxg
              exact hcon ⟨x, hxf, hk, hxg⟩⟩
          obtain ⟨x, hxf, ⟨k, hkE, hkf, hxk⟩, hxg⟩ := hx
          have hke : k = e := by
            by_contra hke
            exact hxg (hg x hxf ⟨k, Finset.mem_erase.2 ⟨hke, hkE⟩, hkf, hxk⟩)
          subst hke
          refine ⟨⟨hfE'.1, x, ?_⟩, hfE'.2⟩
          intro h hh
          constructor
          · intro hxh
            by_contra hcon
            push_neg at hcon
            exact hxg (hg x hxf ⟨h, Finset.mem_erase.2 ⟨hcon.1, hh⟩, hcon.2, hxh⟩)
          · rintro (rfl | rfl)
            · exact hxk
            · exact hxf
        by_cases hp : h1 = p
        · exact ⟨h2', (priv h2' hear2).2, (priv h2' hear2).1, fun e => hne (hp.trans e.symm)⟩
        · exact ⟨h1, (priv h1 hear1).2, (priv h1 hear1).1, hp⟩


theorem rip_snoc (l' : List (Finset α)) (d : Finset α) (f : Finset α) (hf : f ∈ l')
    (hl : IsRIOrder l') (hd : d ∩ (l'.foldr (· ∪ ·) ∅) ⊆ f) : IsRIOrder (l' ++ [d]) := by
  intro k hk0 hk
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < l'.length
  · obtain ⟨j, hj, hsub⟩ := hl k hk0 hlt
    refine ⟨j, hj, ?_⟩
    have e1 : (l' ++ [d]).getD k ∅ = l'.getD k ∅ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    have e2 : (l' ++ [d]).getD j ∅ = l'.getD j ∅ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < l'.length)]
    have e3 : prefixUnion (l' ++ [d]) k = prefixUnion l' k := by
      unfold prefixUnion
      rw [List.take_append_of_le_length (by omega)]
    unfold Nset
    rw [e1, e2, e3]
    exact hsub
  · have hk' : k = l'.length := by omega
    subst hk'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    refine ⟨j, hj, ?_⟩
    have e1 : (l' ++ [d]).getD l'.length ∅ = d := by
      simp [List.getD_eq_getElem?_getD]
    have e2 : (l' ++ [d]).getD j ∅ = l'[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    have e3 : prefixUnion (l' ++ [d]) l'.length = l'.foldr (· ∪ ·) ∅ := by
      unfold prefixUnion
      rw [List.take_left' rfl]
    unfold Nset
    rw [e1, e2, e3]
    exact hd

theorem rip_of_noCyc : ∀ n : ℕ, ∀ E : Finset (Finset α), E.card = n → NoCyc E → HasRIP E.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hn hE
    by_cases h2 : 2 ≤ n
    · obtain ⟨d, -, -, hd, -⟩ := two_ears_aux n E hn hE h2
      obtain ⟨hdE, g, hgE, hgd, hg⟩ := hd
      have hc : (E.erase d).card = n - 1 := by rw [Finset.card_erase_of_mem hdE, hn]
      obtain ⟨l', hl'1, hl'2⟩ := ih (n-1) (by omega) (E.erase d) hc (hE.mono (Finset.erase_subset _ _))
      have hmem : ∀ y, y ∈ l' ↔ y ∈ E.erase d := by
        intro y
        rw [← Multiset.mem_coe, hl'1]; rfl
      refine ⟨l' ++ [d], ?_, ?_⟩
      · rw [← Multiset.coe_add, hl'1, Finset.erase_val]
        rw [add_comm]
        have := Multiset.cons_erase (Finset.mem_def.1 hdE)
        simpa [Multiset.singleton_add] using this
      · refine rip_snoc l' d g ((hmem g).2 (Finset.mem_erase.2 ⟨hgd, hgE⟩)) hl'2 ?_
        intro x hx
        rw [Finset.mem_inter] at hx
        obtain ⟨hxd, hxl⟩ := hx
        rw [mem_prefixUnion_full] at hxl
        obtain ⟨y, hy, hxy⟩ := hxl
        have hy' := (hmem y).1 hy
        exact hg x hxd ⟨y, (Finset.mem_erase.1 hy').2, (Finset.mem_erase.1 hy').1, hxy⟩
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · rw [Finset.card_eq_zero] at hn
        subst hn
        exact ⟨[], rfl, fun k hk => by simp at *⟩
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hn
        exact ⟨[a], by simp, fun k hk0 hk => by simp at hk; omega⟩


theorem no_rip_of_cycle (t : ℕ) (v : Fin t → α) (e : Fin t → Finset α) (h3 : 3 ≤ t)
    (hv : Function.Injective v) (he : Function.Injective e)
    (hm : ∀ i j, v i ∈ e j ↔ (j = i ∨ (j.val + 1) % t = i.val)) :
    ¬ HasRIP (Finset.univ.image e).val := by
  rintro ⟨l, hl, hri⟩
  have ht0 : 0 < t := by omega
  have hnd : l.Nodup := by
    have := (Finset.univ.image e).nodup
    rw [← hl] at this
    exact Multiset.coe_nodup.1 this
  have hmem : ∀ y, y ∈ l ↔ ∃ i, e i = y := by
    intro y
    rw [← Multiset.mem_coe, hl]
    simp [Finset.mem_val, Finset.mem_image]
  rcases List.eq_nil_or_concat l with rfl | ⟨init, last, rfl⟩
  · have := (hmem (e ⟨0, ht0⟩)).2 ⟨_, rfl⟩
    simp at this
  · simp only [List.concat_eq_append] at hnd hmem hri
    obtain ⟨i, hi⟩ := (hmem last).1 (by simp)
    subst hi
    let i1 : Fin t := ⟨(i.val + t - 1) % t, Nat.mod_lt _ ht0⟩
    let i2 : Fin t := ⟨(i.val + 1) % t, Nat.mod_lt _ ht0⟩
    have hi1 : (i1.val + 1) % t = i.val := by
      show (((i.val + t - 1) % t) + 1) % t = i.val
      rw [mod_pred_aux t _ i.2, mod_succ_aux t _ (by split_ifs <;> omega)]
      have := i.2
      split_ifs <;> omega
    have hi1n : i1 ≠ i := by
      intro h
      have h' : (i.val + t - 1) % t = i.val := congrArg Fin.val h
      rw [mod_pred_aux t _ i.2] at h'
      have := i.2
      split_ifs at h' <;> omega
    have hi2n : i2 ≠ i := by
      intro h
      have h' : (i.val + 1) % t = i.val := congrArg Fin.val h
      rw [mod_succ_aux t _ i.2] at h'
      have := i.2
      split_ifs at h' <;> omega
    have hnd' := hnd
    rw [List.nodup_append] at hnd'
    have hlast : e i ∉ init := fun h => hnd'.2.2 (e i) h (e i) (by simp) rfl
    have hin : ∀ j : Fin t, j ≠ i → e j ∈ init := by
      intro j hj
      have := (hmem (e j)).2 ⟨j, rfl⟩
      rw [List.mem_append] at this
      rcases this with h | h
      · exact h
      · exact absurd (he (List.mem_singleton.1 h)) hj
    have hpos : 0 < init.length := by
      have := hin i1 hi1n
      exact List.length_pos_of_mem this
    obtain ⟨j, hj, hsub⟩ := hri init.length (by simpa using hpos) (by simp)
    have e1 : (init ++ [e i]).getD init.length ∅ = e i := by
      simp [List.getD_eq_getElem?_getD]
    have e2 : (init ++ [e i]).getD j ∅ = init[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    have e3 : prefixUnion (init ++ [e i]) init.length = init.foldr (· ∪ ·) ∅ := by
      unfold prefixUnion
      rw [List.take_left' rfl]
    unfold Nset at hsub
    rw [e1, e2, e3] at hsub
    have hjm : init[j] ∈ init := List.getElem_mem hj
    obtain ⟨a, ha⟩ := (hmem init[j]).1 (by simp [hjm])
    have han : a ≠ i := by
      intro h; subst h; exact hlast (ha ▸ hjm)
    have hx1 : v i ∈ init[j] := by
      apply hsub
      rw [Finset.mem_inter, mem_prefixUnion_full]
      refine ⟨(hm i i).2 (Or.inl rfl), e i1, hin i1 hi1n, (hm i i1).2 (Or.inr hi1)⟩
    have hx2 : v i2 ∈ init[j] := by
      apply hsub
      rw [Finset.mem_inter, mem_prefixUnion_full]
      refine ⟨(hm i2 i).2 (Or.inr rfl), e i2, hin i2 hi2n, (hm i2 i2).2 (Or.inl rfl)⟩
    rw [← ha, hm] at hx1 hx2
    have ha1 : (a.val + 1) % t = i.val := hx1.resolve_left han
    rcases hx2 with h | h
    · -- a = i2
      have hai : a.val = (i.val + 1) % t := congrArg Fin.val h.symm ▸ rfl
      rw [hai] at ha1
      have := i.2
      rw [mod_succ_aux t _ (Nat.mod_lt _ ht0)] at ha1
      rw [mod_succ_aux t _ i.2] at ha1
      split_ifs at ha1 <;> omega
    · have h' : (a.val + 1) % t = (i.val + 1) % t := h
      rw [mod_succ_aux t _ a.2] at h' ha1
      rw [mod_succ_aux t _ i.2] at h'
      have := i.2
      have := a.2
      split_ifs at h' ha1 <;> omega


theorem main {α : Type*} [Fintype α] [DecidableEq α] (G : Hypergraph α) :
    IsBetaAcyclic G ↔ ∀ E' ⊆ G.E, HasRIP E'.val := by
  constructor
  · intro hG E' hsub
    apply rip_of_noCyc E'.card E' rfl
    intro t v e h3 hv he hm hc
    exact hG t v e ⟨h3, hv, he, fun i => G.edge_subset _ (hsub (hm i)) ((hc i i).2 (Or.inl rfl)),
      fun i => hsub (hm i), hc⟩
  · intro h t v e ⟨h3, hv, he, _, heE, hc⟩
    refine no_rip_of_cycle t v e h3 hv he hc (h (Finset.univ.image e) ?_)
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact heE i

end RunIntersect.Tight

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (G : RunIntersect.Tight.Hypergraph α) :
    RunIntersect.Tight.IsBetaAcyclic G ↔ ∀ E' ⊆ G.E, RunIntersect.Tight.HasRIP E'.val :=
  RunIntersect.Tight.main G
