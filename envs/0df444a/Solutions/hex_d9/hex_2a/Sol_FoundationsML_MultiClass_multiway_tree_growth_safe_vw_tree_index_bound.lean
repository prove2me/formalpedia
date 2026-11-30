-- Prove2me | solution 1 for FoundationsML.MultiClass.multiway_tree_growth_safe_vw_tree_index_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:07:08.043137+00:00
-- url     : https://prove2.me/submissions/fd9934d6-7800-4a0f-9659-05098a249942

import Mathlib
import Theorems.hex_8b.hex_36.Thm_FoundationsML_MultiClass_multiway_tree_growth_vw_run_invariant

open Finset

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ) (hn : 0 < n)
    (parent : Fin n → Fin n) (hpar : ∀ c : Fin n, c ≠ ⟨0, hn⟩ → parent c < c)
    (w : Fin n → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : w ⟨0, hn⟩ ≤ 1) :
    let e : ℕ → ℝ := fun j => ∏ i ∈ range (j - 1), (1 - γ / (i + 1))
    -- the children of a node; node `⟨0, hn⟩` is the root
    let kids : Fin n → Finset (Fin n) := fun m => univ.filter fun c => c ≠ ⟨0, hn⟩ ∧ parent c = m
    -- locally well-formed: an internal node `m` (visitation count `|C(m)| ≥ 2`) has children
    -- of total weight at most `e(|C(m)|) w_m`
    (∀ m, (kids m).Nonempty → 2 ≤ (kids m).card ∧ ∑ c ∈ kids m, w c ≤ e (kids m).card * w m) →
    -- globally safe: `e(1) w_l / 1 ≤ e(v_m - 1) w_m / (v_m - 1)` for every leaf `l` and internal `m`
    (∀ l m, kids l = ∅ → (kids m).Nonempty →
      w l ≤ e ((kids m).card - 1) * w m / (((kids m).card - 1 : ℕ) : ℝ)) →
    -- `I(T) ≤ e(|T|)`, where leaves have visitation count 1
    ∑ l ∈ univ.filter (fun l => kids l = ∅), w l ≤ e (univ.filter fun l => kids l = ∅).card := by
  intro e kids hloc hglob
  classical
  set root : Fin n := ⟨0, hn⟩ with hroot
  -- facts about `e`
  have hfac : ∀ i : ℕ, 0 < 1 - γ / ((i : ℝ) + 1) := by
    intro i
    have : γ / ((i : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    linarith
  have hepos : ∀ j, 0 < e j := fun j => prod_pos fun i _ => hfac i
  have hesucc : ∀ j, 1 ≤ j → e (j + 1) = (1 - γ / j) * e j := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [e, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, prod_range_succ]
    push_cast; ring
  have he1 : e 1 = 1 := by simp [e]
  have hratio : ∀ a b : ℕ, 1 ≤ a → a ≤ b → e b / (b : ℝ) ≤ e a / (a : ℝ) := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hj1 : 1 ≤ j := le_trans ha hj
      have hjR : (0 : ℝ) < j := by exact_mod_cast hj1
      refine le_trans ?_ ih
      rw [hesucc j hj1]; push_cast
      rw [div_le_div_iff₀ (by positivity) hjR]
      have e2 : (1 - γ / (j : ℝ)) * e j * j = e j * (j - γ) := by field_simp
      rw [e2]
      have := hepos j
      nlinarith
  -- the VW procedure and its invariant (Lemma 5.1)
  let I : Multiset (ℝ × ℕ) → ℝ := fun T => (T.map fun q => e q.2 * q.1).sum
  let size : Multiset (ℝ × ℕ) → ℕ := fun T => (T.map Prod.snd).sum
  let step : Multiset (ℝ × ℕ) → Multiset (ℝ × ℕ) → Prop := fun T T' =>
      ∃ w v R, T = (w, v) ::ₘ R ∧ (∀ q ∈ T, e q.2 * q.1 / q.2 ≤ e v * w / v) ∧
        (T' = (w, v + 1) ::ₘ R ∨
          ∃ ws : Multiset ℝ, (∀ x ∈ ws, 0 ≤ x) ∧ ws.sum ≤ e (v + 1) * w ∧
            Multiset.card ws ≤ v + 1 ∧ T' = R + ws.map fun x => (x, 1))
  have H : ∀ T, Relation.ReflTransGen step {(w root, 1)} T → I T ≤ e (size T) :=
    FoundationsML.MultiClass.multiway_tree_growth_vw_run_invariant γ hγ0 hγ1 (w root) (hw0 _) hw1
  -- tree vocabulary
  have hmemkids : ∀ c m, c ∈ kids m ↔ c ≠ root ∧ parent c = m := by
    intro c m; simp [kids, hroot]
  have hpi : ∀ c, c ≠ root → (kids (parent c)).Nonempty :=
    fun c hc => ⟨c, (hmemkids c _).2 ⟨hc, rfl⟩⟩
  let F : Finset (Fin n) → Finset (Fin n) := fun G =>
    univ.filter fun x => x ∉ G ∧ (x = root ∨ parent x ∈ G)
  have hmemF : ∀ G x, x ∈ F G ↔ x ∉ G ∧ (x = root ∨ parent x ∈ G) := by
    intro G x; simp [F]
  let cfg : Finset (Fin n) → (Fin n → ℕ) → Multiset (ℝ × ℕ) := fun G v =>
    (F G).val.map fun x => (w x, v x)
  let Lv : Finset (Fin n) := univ.filter (fun l => kids l = ∅)
  let Tfin : Multiset (ℝ × ℕ) := Lv.val.map fun x => (w x, 1)
  let Inv : Finset (Fin n) → (Fin n → ℕ) → Prop := fun G v =>
    (∀ x ∈ G, (kids x).Nonempty) ∧ (∀ x ∈ G, x ≠ root → parent x ∈ G) ∧
    (∀ x, x ∉ G → (kids x).Nonempty → 1 ≤ v x ∧ v x < (kids x).card) ∧
    (∀ x, x ∉ G → ¬ (kids x).Nonempty → v x = 1) ∧
    (∀ x, x ∉ G → x ∉ F G → v x = 1) ∧
    Relation.ReflTransGen step {(w root, 1)} (cfg G v)
  let μ : Finset (Fin n) → (Fin n → ℕ) → ℕ := fun G v =>
    ∑ x ∈ univ.filter (fun x => (kids x).Nonempty ∧ x ∉ G), ((kids x).card - v x)
  -- the end of the simulation
  have hfinal : ∀ G v, Inv G v → (∀ x ∈ F G, ¬ (kids x).Nonempty) → cfg G v = Tfin := by
    intro G v ⟨hGi, hGc, h3, h4, h5, _⟩ hU
    have hall : ∀ x, (kids x).Nonempty → x ∈ G := by
      by_contra hcon
      push Not at hcon
      obtain ⟨x0, hx0i, hx0G⟩ := hcon
      set S := univ.filter (fun x => (kids x).Nonempty ∧ x ∉ G) with hS
      have hSne : S.Nonempty := ⟨x0, by simp [hS, hx0i, hx0G]⟩
      have hxS := mem_filter.1 (min'_mem S hSne)
      apply hU (S.min' hSne) ?_ hxS.2.1
      rw [hmemF]
      refine ⟨hxS.2.2, ?_⟩
      by_cases hxr : S.min' hSne = root
      · exact Or.inl hxr
      · right
        by_contra hpG
        have hpS : parent (S.min' hSne) ∈ S := by
          exact mem_filter.2 ⟨mem_univ _, hpi _ hxr, hpG⟩
        exact absurd (hpar _ hxr) (not_lt.2 (min'_le S _ hpS))
    have hFL : F G = Lv := by
      ext x
      rw [hmemF]
      simp only [Lv, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hxG, _⟩
        by_contra hne
        exact hxG (hall x (nonempty_iff_ne_empty.2 hne))
      · intro hl
        have hxG : x ∉ G := fun h => by
          have := hGi x h; rw [hl] at this; simp at this
        refine ⟨hxG, ?_⟩
        by_cases hxr : x = root
        · exact Or.inl hxr
        · exact Or.inr (hall _ (hpi x hxr))
    show (F G).val.map (fun x => (w x, v x)) = Lv.val.map fun x => (w x, 1)
    rw [hFL]
    refine Multiset.map_congr rfl fun x hx => ?_
    have hl : kids x = ∅ := (mem_filter.1 (show x ∈ Lv from hx)).2
    have hni : ¬ (kids x).Nonempty := by rw [hl]; simp
    have hxG : x ∉ G := fun h => hni (hGi x h)
    rw [h4 x hxG hni]
  -- one step of the simulation
  have hstep : ∀ G v, Inv G v → (∃ x ∈ F G, (kids x).Nonempty) →
      ∃ G' v', Inv G' v' ∧ μ G' v' + 1 = μ G v := by
    intro G v hinv hex
    obtain ⟨hGi, hGc, h3, h4, h5, hrun⟩ := hinv
    set U := (F G).filter (fun x => (kids x).Nonempty) with hUdef
    have hUne : U.Nonempty := by
      obtain ⟨x, hx, hxi⟩ := hex; exact ⟨x, mem_filter.2 ⟨hx, hxi⟩⟩
    obtain ⟨u, huU, humax⟩ := U.exists_max_image (fun x => e (v x) * w x / v x) hUne
    have huF : u ∈ F G := (mem_filter.1 huU).1
    have hui : (kids u).Nonempty := (mem_filter.1 huU).2
    have huG : u ∉ G := ((hmemF G u).1 huF).1
    obtain ⟨hv1, hvk⟩ := h3 u huG hui
    have hk2 := (hloc u hui).1
    set R := ((F G).erase u).val.map fun x => (w x, v x) with hR
    have hval : (F G).val = u ::ₘ ((F G).erase u).val := by
      rw [Finset.erase_val, Multiset.cons_erase (show u ∈ (F G).val from huF)]
    have hcfg : cfg G v = (w u, v u) ::ₘ R := by
      show (F G).val.map (fun x => (w x, v x)) = _
      rw [hval, Multiset.map_cons]
    have hmaxc : ∀ q ∈ cfg G v, e q.2 * q.1 / q.2 ≤ e (v u) * w u / v u := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hq
      have hxF : x ∈ F G := hx
      by_cases hxi : (kids x).Nonempty
      · exact humax x (mem_filter.2 ⟨hxF, hxi⟩)
      · have hxG : x ∉ G := ((hmemF G x).1 hxF).1
        simp only
        rw [h4 x hxG hxi, he1, Nat.cast_one, div_one, one_mul]
        have hl : kids x = ∅ := not_nonempty_iff_eq_empty.1 hxi
        have hg := hglob x u hl hui
        have hr := hratio (v u) ((kids u).card - 1) hv1 (by omega)
        calc w x ≤ e ((kids u).card - 1) * w u / (((kids u).card - 1 : ℕ) : ℝ) := hg
          _ = e ((kids u).card - 1) / (((kids u).card - 1 : ℕ) : ℝ) * w u := by ring
          _ ≤ e (v u) / (v u : ℝ) * w u := mul_le_mul_of_nonneg_right hr (hw0 u)
          _ = e (v u) * w u / v u := by ring
    set v' := Function.update v u (v u + 1) with hv'
    have hv'u : v' u = v u + 1 := by simp [hv']
    have hv'ne : ∀ x, x ≠ u → v' x = v x := fun x hx => by simp [hv', hx]
    have hRv' : ((F G).erase u).val.map (fun x => (w x, v' x)) = R := by
      rw [hR]; refine Multiset.map_congr rfl fun x hx => ?_
      rw [hv'ne x (ne_of_mem_erase (show x ∈ (F G).erase u from hx))]
    set S := univ.filter (fun x => (kids x).Nonempty ∧ x ∉ G) with hS
    have huS : u ∈ S := by rw [hS, mem_filter]; exact ⟨mem_univ _, hui, huG⟩
    have hμsplit : μ G v = ((kids u).card - v u) + ∑ x ∈ S.erase u, ((kids x).card - v x) := by
      show ∑ x ∈ S, ((kids x).card - v x) = _
      exact (add_sum_erase S _ huS).symm
    rcases Nat.lt_or_ge (v u + 1) (kids u).card with hlt | hge
    · -- visit only
      refine ⟨G, v', ⟨hGi, hGc, fun x hxG hxi => ?_, fun x hxG hxi => ?_, fun x hxG hxF => ?_, ?_⟩, ?_⟩
      · by_cases hxu : x = u
        · subst hxu; rw [hv'u]; exact ⟨by omega, hlt⟩
        · rw [hv'ne x hxu]; exact h3 x hxG hxi
      · have hxu : x ≠ u := fun h => hxi (h ▸ hui)
        rw [hv'ne x hxu]; exact h4 x hxG hxi
      · have hxu : x ≠ u := fun h => hxF (h ▸ huF)
        rw [hv'ne x hxu]; exact h5 x hxG hxF
      · refine hrun.tail ⟨w u, v u, R, hcfg, hmaxc, Or.inl ?_⟩
        show (F G).val.map (fun x => (w x, v' x)) = _
        rw [hval, Multiset.map_cons, hRv', hv'u]
      · show ∑ x ∈ S, ((kids x).card - v' x) + 1 = μ G v
        rw [hμsplit, ← add_sum_erase _ _ huS, hv'u]
        have : ∑ x ∈ S.erase u, ((kids x).card - v' x) = ∑ x ∈ S.erase u, ((kids x).card - v x) :=
          sum_congr rfl fun x hx => by rw [hv'ne x (ne_of_mem_erase hx)]
        rw [this]; omega
    · -- visit and grow
      have hk : v u + 1 = (kids u).card := by omega
      have hkid : ∀ c ∈ kids u, c ∉ G ∧ c ∉ F G ∧ c ≠ u := by
        intro c hc
        obtain ⟨hcr, hcp⟩ := (hmemkids c u).1 hc
        refine ⟨fun hcG => huG (hcp ▸ hGc c hcG hcr), fun hcF => ?_, fun hcu => ?_⟩
        · rcases ((hmemF G c).1 hcF).2 with h | h
          · exact hcr h
          · exact huG (hcp ▸ h)
        · subst hcu; exact absurd hcp (ne_of_lt (hpar _ hcr))
      have hdisj : Disjoint ((F G).erase u) (kids u) := by
        rw [disjoint_left]; intro x hx hxk
        exact (hkid x hxk).2.1 (mem_of_mem_erase hx)
      set G' := insert u G with hG'
      have hFG' : F G' = ((F G).erase u).disjUnion (kids u) hdisj := by
        ext x
        rw [disjUnion_eq_union, mem_union, mem_erase, hmemF, hmemF, hmemkids, hG', mem_insert,
          mem_insert]
        constructor
        · rintro ⟨hx1, hx2⟩
          push Not at hx1
          rcases hx2 with h | h | h
          · exact Or.inl ⟨hx1.1, hx1.2, Or.inl h⟩
          · by_cases hxr : x = root
            · exact Or.inl ⟨hx1.1, hx1.2, Or.inl hxr⟩
            · exact Or.inr ⟨hxr, h⟩
          · exact Or.inl ⟨hx1.1, hx1.2, Or.inr h⟩
        · rintro (⟨hxu, hxG, h⟩ | ⟨hxr, hxp⟩)
          · refine ⟨fun h' => h'.elim hxu hxG, ?_⟩
            rcases h with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · have hk' := hkid x ((hmemkids x u).2 ⟨hxr, hxp⟩)
            exact ⟨fun h' => h'.elim hk'.2.2 hk'.1, Or.inr (Or.inl hxp)⟩
      have hcfg' : cfg G' v' = R + ((kids u).val.map w).map fun x => (x, 1) := by
        show (F G').val.map (fun x => (w x, v' x)) = _
        rw [hFG', disjUnion_val, Multiset.map_add, hRv', Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun c hc => ?_
        have hk' := hkid c (show c ∈ kids u from hc)
        simp only [Function.comp_apply]
        rw [hv'ne c hk'.2.2, h5 c hk'.1 hk'.2.1]
      refine ⟨G', v', ⟨fun x hx => ?_, fun x hx hxr => ?_, fun x hxG hxi => ?_,
        fun x hxG hxi => ?_, fun x hxG hxF => ?_, ?_⟩, ?_⟩
      · rcases mem_insert.1 hx with rfl | hx
        · exact hui
        · exact hGi x hx
      · rcases mem_insert.1 hx with rfl | hx
        · rcases ((hmemF G x).1 huF).2 with h | h
          · exact absurd h hxr
          · exact mem_insert_of_mem h
        · exact mem_insert_of_mem (hGc x hx hxr)
      · have hxu : x ≠ u := fun h => hxG (h ▸ mem_insert_self _ _)
        rw [hv'ne x hxu]; exact h3 x (fun h => hxG (mem_insert_of_mem h)) hxi
      · have hxu : x ≠ u := fun h => hxG (h ▸ mem_insert_self _ _)
        rw [hv'ne x hxu]; exact h4 x (fun h => hxG (mem_insert_of_mem h)) hxi
      · have hxu : x ≠ u := fun h => hxG (h ▸ mem_insert_self _ _)
        rw [hv'ne x hxu]
        refine h5 x (fun h => hxG (mem_insert_of_mem h)) fun hxF' => hxF ?_
        rw [hFG', mem_disjUnion]; exact Or.inl (mem_erase.2 ⟨hxu, hxF'⟩)
      · refine hrun.tail ⟨w u, v u, R, hcfg, hmaxc, Or.inr ⟨(kids u).val.map w, ?_, ?_, ?_, hcfg'⟩⟩
        · intro x hx; obtain ⟨c, _, rfl⟩ := Multiset.mem_map.1 hx; exact hw0 c
        · rw [hk]; exact (hloc u hui).2
        · rw [Multiset.card_map]; show (kids u).card ≤ v u + 1; omega
      · have hS' : univ.filter (fun x => (kids x).Nonempty ∧ x ∉ G') = S.erase u := by
          ext x; simp only [hS, hG', mem_filter, mem_univ, true_and, mem_erase, mem_insert]
          push Not; tauto
        show ∑ x ∈ univ.filter (fun x => (kids x).Nonempty ∧ x ∉ G'), ((kids x).card - v' x) + 1 =
          μ G v
        rw [hS', hμsplit]
        have : ∑ x ∈ S.erase u, ((kids x).card - v' x) = ∑ x ∈ S.erase u, ((kids x).card - v x) :=
          sum_congr rfl fun x hx => by rw [hv'ne x (ne_of_mem_erase hx)]
        rw [this]; omega
  -- run the simulation to the end
  have hmain : ∀ N G v, μ G v = N → Inv G v → Relation.ReflTransGen step {(w root, 1)} Tfin := by
    intro N
    induction N with
    | zero =>
      intro G v hμ hinv
      have hU : ∀ x ∈ F G, ¬ (kids x).Nonempty := by
        intro x hxF hxi
        have hxG : x ∉ G := ((hmemF G x).1 hxF).1
        have hpos := hinv.2.2.1 x hxG hxi
        have : 0 < μ G v := by
          apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          exact ⟨x, mem_filter.2 ⟨mem_univ _, hxi, hxG⟩, by omega⟩
        omega
      rw [← hfinal G v hinv hU]; exact hinv.2.2.2.2.2
    | succ N ih =>
      intro G v hμ hinv
      by_cases hU : ∀ x ∈ F G, ¬ (kids x).Nonempty
      · rw [← hfinal G v hinv hU]; exact hinv.2.2.2.2.2
      push Not at hU
      obtain ⟨G', v', hinv', hμ'⟩ := hstep G v hinv hU
      exact ih G' v' (by omega) hinv'
  have hinit : Inv ∅ (fun _ => 1) := by
    refine ⟨fun x hx => absurd hx (notMem_empty x), fun x hx => absurd hx (notMem_empty x),
      fun x _ hxi => ⟨le_rfl, by have := (hloc x hxi).1; show 1 < _; omega⟩, fun _ _ _ => rfl,
      fun _ _ _ => rfl, ?_⟩
    have : cfg ∅ (fun _ => 1) = {(w root, 1)} := by
      have hF0 : F ∅ = {root} := by
        ext x; rw [hmemF, mem_singleton]; simp
      show (F ∅).val.map (fun x => (w x, 1)) = _
      rw [hF0]; rfl
    rw [this]
  have hrunfin := hmain _ ∅ (fun _ => 1) rfl hinit
  have hfin := H Tfin hrunfin
  have hI : I Tfin = ∑ l ∈ Lv, w l := by
    show (((Lv.val.map fun x => (w x, 1))).map fun q => e q.2 * q.1).sum = _
    rw [Multiset.map_map]
    simp only [Function.comp_apply, he1, one_mul]
    rfl
  have hsize : size Tfin = Lv.card := by
    show (((Lv.val.map fun x => (w x, 1))).map Prod.snd).sum = _
    rw [Multiset.map_map]
    simp only [Function.comp_apply, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
      mul_one]
    rfl
  rw [hI, hsize] at hfin
  exact hfin
